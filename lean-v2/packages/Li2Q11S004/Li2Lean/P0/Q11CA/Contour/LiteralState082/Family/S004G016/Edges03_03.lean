/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082P03U : Rat := ((32047726334555139 : Rat) / 21562885464305000)
def q11EdgeS004G016082P03LogArgument : Rat := ((1276054604287413759061316687559321 : Rat) / 464958029546735855429133025000000)
def q11EdgeS004G016082P03AtanArgument : Rat := ((10682575444851713 : Rat) / 5259888476562500)
theorem q11EdgeS004G016082P03U_exact : q11EdgeS004G016082X - pinnedEdge 3 = q11EdgeS004G016082P03U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (20 : Int) * 5390721366076250) * (21562885464305000 : Int) = (32047726334555139 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 3) = N3.frac (32047726334555139) (21562885464305000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P03U = N3.frac (32047726334555139) (21562885464305000) := rfl
  have hInt9 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32047726334555139 : Int) * 21562885464305000 = (32047726334555139 : Int) * 21562885464305000 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 3) = q11EdgeS004G016082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P03LogArgument_exact : q11EdgeS004G016082P03U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P03LogArgument := by
  have hBridge1 : q11EdgeS004G016082P03U = N3.frac (32047726334555139) (21562885464305000) := rfl
  have hInt2 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32047726334555139 : Int) * (32047726334555139 : Int) * (464958029546735855429133025000000 : Int) = (1027056763214538965054969031309321 : Int) * 21562885464305000 * 21562885464305000 := rfl
  have hBridge6 : (q11EdgeS004G016082P03U * q11EdgeS004G016082P03U) = N3.frac (1027056763214538965054969031309321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03U ^ 2) = (q11EdgeS004G016082P03U * q11EdgeS004G016082P03U) := pow_two q11EdgeS004G016082P03U
  have hBridge8 : (q11EdgeS004G016082P03U ^ 2) = N3.frac (1027056763214538965054969031309321) (464958029546735855429133025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1027056763214538965054969031309321 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 464958029546735855429133025000000) * (464958029546735855429133025000000 : Int) = (1276054604287413759061316687559321 : Int) * 464958029546735855429133025000000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P03U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (1276054604287413759061316687559321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P03LogArgument = N3.frac (1276054604287413759061316687559321) (464958029546735855429133025000000) := rfl
  have hInt23 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276054604287413759061316687559321 : Int) * 464958029546735855429133025000000 = (1276054604287413759061316687559321 : Int) * 464958029546735855429133025000000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P03U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P03AtanArgument_exact : q11EdgeS004G016082P03U / q11EdgeS004G016082Y = q11EdgeS004G016082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P03U = N3.frac (32047726334555139) (21562885464305000) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5259888476562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32047726334555139 : Int) * 8625154185722 * (5259888476562500 : Int) = (10682575444851713 : Int) * 21562885464305000 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P03U / q11EdgeS004G016082Y) = N3.frac (10682575444851713) (5259888476562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P03AtanArgument = N3.frac (10682575444851713) (5259888476562500) := rfl
  have hInt10 : (5259888476562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5259888476562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10682575444851713 : Int) * 5259888476562500 = (10682575444851713 : Int) * 5259888476562500 := rfl
  have hBridge13 : (q11EdgeS004G016082P03U / q11EdgeS004G016082Y) = q11EdgeS004G016082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P03LogK : Int := 2
def q11EdgeS004G016082P03LogDown : Rat := ((188597247753 : Rat) / 274877906944)
def q11EdgeS004G016082P03LogUp : Rat := ((754388991013 : Rat) / 1099511627776)
def q11EdgeS004G016082P03LogY : Rat := ((-86280659191 : Rat) / 463475154697)
theorem q11EdgeS004G016082P03LogK_exact : logRed q11EdgeS004G016082P03LogArgument = q11EdgeS004G016082P03LogK := by
  have hBridge1 : q11EdgeS004G016082P03LogArgument = N3.frac (1276054604287413759061316687559321) (464958029546735855429133025000000) := rfl
  have hInt2 : (464958029546735855429133025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (206965944709081100989897998295081 : Int) * 1276054604287413759061316687559321 + (-568007927369648540111753332750202 : Int) * 464958029546735855429133025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P03LogArgument.num = (1276054604287413759061316687559321 : Int) ∧ q11EdgeS004G016082P03LogArgument.den = (464958029546735855429133025000000 : Nat) := N3.canonical hInt2 (206965944709081100989897998295081) (-568007927369648540111753332750202) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1276054604287413759061316687559321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1276054604287413759061316687559321 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1276054604287413759061316687559321 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 464958029546735855429133025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (464958029546735855429133025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 464958029546735855429133025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276054604287413759061316687559321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (1276054604287413759061316687559321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P03LogArgument / pow2z (1 : Int)) = N3.frac (1276054604287413759061316687559321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt41 : (4 : Int) * 929916059093471710858266050000000 < (1276054604287413759061316687559321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108499576488354433750885862677962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G016082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1276054604287413759061316687559321 : Int) - (Nat.log2 464958029546735855429133025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G016082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G016082P03LogDown_exact : rdn (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK) = q11EdgeS004G016082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogArgument = N3.frac (1276054604287413759061316687559321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1276054604287413759061316687559321 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1276054604287413759061316687559321 : Int) * 464958029546735855429133025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK) = N3.frac (1276054604287413759061316687559321) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1859832118186943421716532100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754388991012 : Int) * 1859832118186943421716532100000000 ≤ (1276054604287413759061316687559321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354868073661920933471956071300096 rfl
  have hInt18 : (1276054604287413759061316687559321 : Int) * 1099511627776 < ((754388991012 : Int)+1) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1504964044525022488244576028699903 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK)) = N3.frac (754388991012) 1099511627776 := root129_rdn_cert (754388991012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P03LogDown = N3.frac (188597247753) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754388991012 : Int) * 274877906944 = (188597247753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK)) = q11EdgeS004G016082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P03LogUp_exact : rup (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK) = q11EdgeS004G016082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogArgument = N3.frac (1276054604287413759061316687559321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1859832118186943421716532100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1276054604287413759061316687559321 : Int) * 1 * (1859832118186943421716532100000000 : Int) = (1276054604287413759061316687559321 : Int) * 464958029546735855429133025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK) = N3.frac (1276054604287413759061316687559321) (1859832118186943421716532100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1859832118186943421716532100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754388991013 : Int)-1) * 1859832118186943421716532100000000 < (1276054604287413759061316687559321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354868073661920933471956071300095 rfl
  have hInt18 : (1276054604287413759061316687559321 : Int) * 1099511627776 ≤ (754388991013 : Int) * 1859832118186943421716532100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1504964044525022488244576028699904 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK)) = N3.frac (754388991013) 1099511627776 := root129_rup_cert (754388991013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P03LogUp = N3.frac (754388991013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754388991013 : Int) * 1099511627776 = (754388991013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P03LogArgument / pow2z q11EdgeS004G016082P03LogK)) = q11EdgeS004G016082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P03LogY_exact : logCoordinate q11EdgeS004G016082P03LogDown = q11EdgeS004G016082P03LogY := by
  have hBridge1 : q11EdgeS004G016082P03LogDown = N3.frac (188597247753) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188597247753 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86280659191 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P03LogDown - (1 : Rat)) = N3.frac (-86280659191) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188597247753 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463475154697 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P03LogDown + (1 : Rat)) = N3.frac (463475154697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86280659191 : Int) * 274877906944 * (463475154697 : Int) = (-86280659191 : Int) * 274877906944 * (463475154697 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P03LogDown - (1 : Rat)) / (q11EdgeS004G016082P03LogDown + (1 : Rat))) = N3.frac (-86280659191) (463475154697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P03LogDown = ((q11EdgeS004G016082P03LogDown - (1 : Rat)) / (q11EdgeS004G016082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P03LogDown = N3.frac (-86280659191) (463475154697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt23 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86280659191 : Int) * 463475154697 = (-86280659191 : Int) * 463475154697 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P03LogDown = q11EdgeS004G016082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P03LogH0 : Rat := ((1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932 : Rat) / 1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785)
def q11EdgeS004G016082P03LogH1 : Rat := ((2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387 : Rat) / 7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865)
def q11EdgeS004G016082P03LogH2 : Rat := ((7043723737936423861938035707868698741803597710240065989767864804922347872 : Rat) / 34344878742963189652253493956640077652019289480653338841647546110510516985)
def q11EdgeS004G016082P03LogH3 : Rat := ((4694780306265070084967135678876545922778277417295 : Rat) / 31977099399574976301111936244947212758585425669333)
def q11EdgeS004G016082P03LogH4 : Rat := ((2429900578589390327750228 : Rat) / 21266112683119400035019091)
def q11EdgeS004G016082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P03LogP1 : Rat := ((7444352150433492774481 : Rat) / 214809219021408081161809)
def q11EdgeS004G016082P03LogP2 : Rat := ((55418378939663768235622110953827235124819361 : Rat) / 46143000576587267389771913773372601383240152481)
def q11EdgeS004G016082P03LogP3 : Rat := ((412553928433024160185749434056393515544449117861775231143835526641 : Rat) / 9911941917161093694734053089939416349789116733233286822986304793798129)
def q11EdgeS004G016082P03LogP4 : Rat := ((3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321 : Rat) / 2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361)
def q11EdgeS004G016082P03LogP5 : Rat := ((22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401 : Rat) / 457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049)
def q11EdgeS004G016082P03LogP6 : Rat := ((170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881 : Rat) / 98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641)
theorem q11EdgeS004G016082P03LogH6_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 6 0 = q11EdgeS004G016082P03LogH6 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P03LogH5_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 5 1 = q11EdgeS004G016082P03LogH5 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7444352150433492774481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214809219021408081161809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH6)) = q11EdgeS004G016082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 5 0 q11EdgeS004G016082P03LogH6 q11EdgeS004G016082P03LogH5 q11EdgeS004G016082P03LogH6_exact hBridge32
theorem q11EdgeS004G016082P03LogH4_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 4 2 = q11EdgeS004G016082P03LogH4 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH4 = N3.frac (2429900578589390327750228) (21266112683119400035019091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2362901409235488892779899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7444352150433492774481 : Int) * (1 : Int) * (2362901409235488892779899 : Int) = (7444352150433492774481 : Int) * 214809219021408081161809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH5) = N3.frac (7444352150433492774481) (2362901409235488892779899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2362901409235488892779899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21266112683119400035019091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2362901409235488892779899 + (7444352150433492774481 : Int) * 9) * (21266112683119400035019091 : Int) = (2429900578589390327750228 : Int) * 9 * 2362901409235488892779899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH5)) = N3.frac (2429900578589390327750228) (21266112683119400035019091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21266112683119400035019091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21266112683119400035019091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2429900578589390327750228 : Int) * 21266112683119400035019091 = (2429900578589390327750228 : Int) * 21266112683119400035019091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH5)) = q11EdgeS004G016082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 4 1 q11EdgeS004G016082P03LogH5 q11EdgeS004G016082P03LogH4 q11EdgeS004G016082P03LogH5_exact hBridge32
theorem q11EdgeS004G016082P03LogH3_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 3 3 = q11EdgeS004G016082P03LogH3 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH3 = N3.frac (4694780306265070084967135678876545922778277417295) (31977099399574976301111936244947212758585425669333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P03LogH4 = N3.frac (2429900578589390327750228) (21266112683119400035019091) := rfl
  have hInt19 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21266112683119400035019091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4568157057082139471587419463563887536940775095619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7444352150433492774481 : Int) * (2429900578589390327750228 : Int) * (4568157057082139471587419463563887536940775095619 : Int) = (18089035597561516197102316473236912262500331668 : Int) * 214809219021408081161809 * 21266112683119400035019091 := rfl
  have hBridge23 : ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH4) = N3.frac (18089035597561516197102316473236912262500331668) (4568157057082139471587419463563887536940775095619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4568157057082139471587419463563887536940775095619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31977099399574976301111936244947212758585425669333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4568157057082139471587419463563887536940775095619 + (18089035597561516197102316473236912262500331668 : Int) * 7) * (31977099399574976301111936244947212758585425669333 : Int) = (4694780306265070084967135678876545922778277417295 : Int) * 7 * 4568157057082139471587419463563887536940775095619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH4)) = N3.frac (4694780306265070084967135678876545922778277417295) (31977099399574976301111936244947212758585425669333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31977099399574976301111936244947212758585425669333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31977099399574976301111936244947212758585425669333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4694780306265070084967135678876545922778277417295 : Int) * 31977099399574976301111936244947212758585425669333 = (4694780306265070084967135678876545922778277417295 : Int) * 31977099399574976301111936244947212758585425669333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH4)) = q11EdgeS004G016082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 3 2 q11EdgeS004G016082P03LogH4 q11EdgeS004G016082P03LogH3 q11EdgeS004G016082P03LogH4_exact hBridge32
theorem q11EdgeS004G016082P03LogH2_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 2 4 = q11EdgeS004G016082P03LogH2 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH2 = N3.frac (7043723737936423861938035707868698741803597710240065989767864804922347872) (34344878742963189652253493956640077652019289480653338841647546110510516985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P03LogH3 = N3.frac (4694780306265070084967135678876545922778277417295) (31977099399574976301111936244947212758585425669333) := rfl
  have hInt19 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31977099399574976301111936244947212758585425669333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6868975748592637930450698791328015530403857896130667768329509222102103397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7444352150433492774481 : Int) * (4694780306265070084967135678876545922778277417295 : Int) * (6868975748592637930450698791328015530403857896130667768329509222102103397 : Int) = (34949597868757186297467383308136642279947962821879644287671116564048895 : Int) * 214809219021408081161809 * 31977099399574976301111936244947212758585425669333 := rfl
  have hBridge23 : ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH3) = N3.frac (34949597868757186297467383308136642279947962821879644287671116564048895) (6868975748592637930450698791328015530403857896130667768329509222102103397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6868975748592637930450698791328015530403857896130667768329509222102103397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34344878742963189652253493956640077652019289480653338841647546110510516985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6868975748592637930450698791328015530403857896130667768329509222102103397 + (34949597868757186297467383308136642279947962821879644287671116564048895 : Int) * 5) * (34344878742963189652253493956640077652019289480653338841647546110510516985 : Int) = (7043723737936423861938035707868698741803597710240065989767864804922347872 : Int) * 5 * 6868975748592637930450698791328015530403857896130667768329509222102103397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH3)) = N3.frac (7043723737936423861938035707868698741803597710240065989767864804922347872) (34344878742963189652253493956640077652019289480653338841647546110510516985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34344878742963189652253493956640077652019289480653338841647546110510516985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34344878742963189652253493956640077652019289480653338841647546110510516985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7043723737936423861938035707868698741803597710240065989767864804922347872 : Int) * 34344878742963189652253493956640077652019289480653338841647546110510516985 = (7043723737936423861938035707868698741803597710240065989767864804922347872 : Int) * 34344878742963189652253493956640077652019289480653338841647546110510516985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH3)) = q11EdgeS004G016082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 2 3 q11EdgeS004G016082P03LogH3 q11EdgeS004G016082P03LogH2 q11EdgeS004G016082P03LogH3_exact hBridge32
theorem q11EdgeS004G016082P03LogH1_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 1 5 = q11EdgeS004G016082P03LogH1 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH1 = N3.frac (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387) (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P03LogH2 = N3.frac (7043723737936423861938035707868698741803597710240065989767864804922347872) (34344878742963189652253493956640077652019289480653338841647546110510516985) := rfl
  have hInt19 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34344878742963189652253493956640077652019289480653338841647546110510516985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7444352150433492774481 : Int) * (7043723737936423861938035707868698741803597710240065989767864804922347872 : Int) * (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) = (52435959955566456885765459822147851388955158512800307696469827271906010035392225204793926254432 : Int) * 214809219021408081161809 * 34344878742963189652253493956640077652019289480653338841647546110510516985 := rfl
  have hBridge23 : ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH2) = N3.frac (52435959955566456885765459822147851388955158512800307696469827271906010035392225204793926254432) (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 + (52435959955566456885765459822147851388955158512800307696469827271906010035392225204793926254432 : Int) * 3) * (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) = (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387 : Int) * 3 * 7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH2)) = N3.frac (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387) (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387 : Int) * 7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 = (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387 : Int) * 7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH2)) = q11EdgeS004G016082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 1 4 q11EdgeS004G016082P03LogH2 q11EdgeS004G016082P03LogH1 q11EdgeS004G016082P03LogH2_exact hBridge32
theorem q11EdgeS004G016082P03LogH0_exact : hsum (q11EdgeS004G016082P03LogY ^ 2) 0 6 = q11EdgeS004G016082P03LogH0 := by
  have hBridge1 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt2 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge6 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge8 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P03LogH0 = N3.frac (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932) (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P03LogH1 = N3.frac (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387) (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865) := rfl
  have hInt19 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7444352150433492774481 : Int) * (2511634820009193945742865211642484628098243231887717778988649119166147606717817759392244602196387 : Int) * (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) = (18697494073439081516366754522919437891730423339012981315840361926941017816160671199688323652263247294642357947064000147 : Int) * 214809219021408081161809 * 7377596580160882466571299255461010330127864220124752413876537875682724790047276602562352027825865 := rfl
  have hBridge23 : ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH1) = N3.frac (18697494073439081516366754522919437891730423339012981315840361926941017816160671199688323652263247294642357947064000147) (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 + (18697494073439081516366754522919437891730423339012981315840361926941017816160671199688323652263247294642357947064000147 : Int) * 1) * (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) = (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932 : Int) * 1 * 1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH1)) = N3.frac (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932) (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932 : Int) * 1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 = (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932 : Int) * 1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P03LogY ^ 2) * q11EdgeS004G016082P03LogH1)) = q11EdgeS004G016082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 0 5 q11EdgeS004G016082P03LogH1 q11EdgeS004G016082P03LogH0 q11EdgeS004G016082P03LogH1_exact hBridge32
theorem q11EdgeS004G016082P03LogP0_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P03LogP0 := by
  have hBridge1 : q11EdgeS004G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P03LogP1_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P03LogP1 := by
  have hBridge1 : q11EdgeS004G016082P03LogP1 = N3.frac (7444352150433492774481) (214809219021408081161809) := rfl
  have hBridge2 : q11EdgeS004G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt4 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge8 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge10 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7444352150433492774481 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 1 * 214809219021408081161809 := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogP0 * (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7444352150433492774481 : Int) * 214809219021408081161809 = (7444352150433492774481 : Int) * 214809219021408081161809 := rfl
  have hBridge19 : (q11EdgeS004G016082P03LogP0 * (q11EdgeS004G016082P03LogY ^ 2)) = q11EdgeS004G016082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 0 q11EdgeS004G016082P03LogP0 q11EdgeS004G016082P03LogP1 q11EdgeS004G016082P03LogP0_exact hBridge19
theorem q11EdgeS004G016082P03LogP2_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P03LogP2 := by
  have hBridge1 : q11EdgeS004G016082P03LogP2 = N3.frac (55418378939663768235622110953827235124819361) (46143000576587267389771913773372601383240152481) := rfl
  have hBridge2 : q11EdgeS004G016082P03LogP1 = N3.frac (7444352150433492774481) (214809219021408081161809) := rfl
  have hBridge3 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt4 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge8 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge10 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge9.trans hBridge8
  have hInt11 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46143000576587267389771913773372601383240152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7444352150433492774481 : Int) * (7444352150433492774481 : Int) * (46143000576587267389771913773372601383240152481 : Int) = (55418378939663768235622110953827235124819361 : Int) * 214809219021408081161809 * 214809219021408081161809 := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogP1 * (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (55418378939663768235622110953827235124819361) (46143000576587267389771913773372601383240152481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46143000576587267389771913773372601383240152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46143000576587267389771913773372601383240152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55418378939663768235622110953827235124819361 : Int) * 46143000576587267389771913773372601383240152481 = (55418378939663768235622110953827235124819361 : Int) * 46143000576587267389771913773372601383240152481 := rfl
  have hBridge19 : (q11EdgeS004G016082P03LogP1 * (q11EdgeS004G016082P03LogY ^ 2)) = q11EdgeS004G016082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 1 q11EdgeS004G016082P03LogP1 q11EdgeS004G016082P03LogP2 q11EdgeS004G016082P03LogP1_exact hBridge19
theorem q11EdgeS004G016082P03LogP3_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P03LogP3 := by
  have hBridge1 : q11EdgeS004G016082P03LogP3 = N3.frac (412553928433024160185749434056393515544449117861775231143835526641) (9911941917161093694734053089939416349789116733233286822986304793798129) := rfl
  have hBridge2 : q11EdgeS004G016082P03LogP2 = N3.frac (55418378939663768235622110953827235124819361) (46143000576587267389771913773372601383240152481) := rfl
  have hBridge3 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt4 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge8 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge10 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge9.trans hBridge8
  have hInt11 : (46143000576587267389771913773372601383240152481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9911941917161093694734053089939416349789116733233286822986304793798129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55418378939663768235622110953827235124819361 : Int) * (7444352150433492774481 : Int) * (9911941917161093694734053089939416349789116733233286822986304793798129 : Int) = (412553928433024160185749434056393515544449117861775231143835526641 : Int) * 46143000576587267389771913773372601383240152481 * 214809219021408081161809 := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogP2 * (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (412553928433024160185749434056393515544449117861775231143835526641) (9911941917161093694734053089939416349789116733233286822986304793798129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9911941917161093694734053089939416349789116733233286822986304793798129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9911941917161093694734053089939416349789116733233286822986304793798129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (412553928433024160185749434056393515544449117861775231143835526641 : Int) * 9911941917161093694734053089939416349789116733233286822986304793798129 = (412553928433024160185749434056393515544449117861775231143835526641 : Int) * 9911941917161093694734053089939416349789116733233286822986304793798129 := rfl
  have hBridge19 : (q11EdgeS004G016082P03LogP2 * (q11EdgeS004G016082P03LogY ^ 2)) = q11EdgeS004G016082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 2 q11EdgeS004G016082P03LogP2 q11EdgeS004G016082P03LogP3 q11EdgeS004G016082P03LogP2_exact hBridge19
theorem q11EdgeS004G016082P03LogP4_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P03LogP4 := by
  have hBridge1 : q11EdgeS004G016082P03LogP4 = N3.frac (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321) (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361) := rfl
  have hBridge2 : q11EdgeS004G016082P03LogP3 = N3.frac (412553928433024160185749434056393515544449117861775231143835526641) (9911941917161093694734053089939416349789116733233286822986304793798129) := rfl
  have hBridge3 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt4 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge8 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge10 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge9.trans hBridge8
  have hInt11 : (9911941917161093694734053089939416349789116733233286822986304793798129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (412553928433024160185749434056393515544449117861775231143835526641 : Int) * (7444352150433492774481 : Int) * (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 : Int) = (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321 : Int) * 9911941917161093694734053089939416349789116733233286822986304793798129 * 214809219021408081161809 := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogP3 * (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321) (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321 : Int) * 2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 = (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321 : Int) * 2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 := rfl
  have hBridge19 : (q11EdgeS004G016082P03LogP3 * (q11EdgeS004G016082P03LogY ^ 2)) = q11EdgeS004G016082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 3 q11EdgeS004G016082P03LogP3 q11EdgeS004G016082P03LogP4 q11EdgeS004G016082P03LogP3_exact hBridge19
theorem q11EdgeS004G016082P03LogP5_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P03LogP5 := by
  have hBridge1 : q11EdgeS004G016082P03LogP5 = N3.frac (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401) (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049) := rfl
  have hBridge2 : q11EdgeS004G016082P03LogP4 = N3.frac (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321) (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361) := rfl
  have hBridge3 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt4 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge8 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge10 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge9.trans hBridge8
  have hInt11 : (2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3071196724300168684940195754763221787176759786390010494162992881200856969773542880448321 : Int) * (7444352150433492774481 : Int) * (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 : Int) = (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401 : Int) * 2129176502210932890785367750493798075072976686904690451335220166142200516608160635660130455361 * 214809219021408081161809 := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogP4 * (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401) (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401 : Int) * 457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 = (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401 : Int) * 457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 := rfl
  have hBridge19 : (q11EdgeS004G016082P03LogP4 * (q11EdgeS004G016082P03LogY ^ 2)) = q11EdgeS004G016082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 4 q11EdgeS004G016082P03LogP4 q11EdgeS004G016082P03LogP5 q11EdgeS004G016082P03LogP4_exact hBridge19
theorem q11EdgeS004G016082P03LogP6_exact : (q11EdgeS004G016082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P03LogP6 := by
  have hBridge1 : q11EdgeS004G016082P03LogP6 = N3.frac (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881) (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641) := rfl
  have hBridge2 : q11EdgeS004G016082P03LogP5 = N3.frac (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401) (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049) := rfl
  have hBridge3 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hInt4 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge8 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge10 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge9.trans hBridge8
  have hInt11 : (457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22863069938948259584091057844683501471587721029587616268510713057859715804682570470044630857754717159428096401 : Int) * (7444352150433492774481 : Int) * (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 : Int) = (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881 : Int) * 457366741598663850898165394169105775392578079647661421841926688275528344623701841213788844095284198613465221092508049 * 214809219021408081161809 := rfl
  have hBridge15 : (q11EdgeS004G016082P03LogP5 * (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881) (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881 : Int) * 98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 = (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881 : Int) * 98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 := rfl
  have hBridge19 : (q11EdgeS004G016082P03LogP5 * (q11EdgeS004G016082P03LogY ^ 2)) = q11EdgeS004G016082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03LogY ^ 2) 5 q11EdgeS004G016082P03LogP5 q11EdgeS004G016082P03LogP6 q11EdgeS004G016082P03LogP5_exact hBridge19
def q11EdgeS004G016082P03LogPositive : QI := ⟨((1110046173175 : Rat) / 1099511627776), ((555023087323 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082P03LogPositive_exact : logPos q11EdgeS004G016082P03LogArgument q11EdgeS004G016082P03LogK = q11EdgeS004G016082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P03LogArgument q11EdgeS004G016082P03LogK q11EdgeS004G016082P03LogDown q11EdgeS004G016082P03LogUp q11EdgeS004G016082P03LogY q11EdgeS004G016082P03LogH0 q11EdgeS004G016082P03LogP6 q11EdgeS004G016082P03LogPositive
    q11EdgeS004G016082P03LogDown_exact q11EdgeS004G016082P03LogUp_exact q11EdgeS004G016082P03LogY_exact q11EdgeS004G016082P03LogH0_exact q11EdgeS004G016082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P03LogDown = N3.frac (188597247753) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G016082P03LogUp = N3.frac (754388991013) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P03LogY = N3.frac (-86280659191) (463475154697) := rfl
  have hBridge7 : q11EdgeS004G016082P03LogH0 = N3.frac (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932) (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785) := rfl
  have hBridge8 : q11EdgeS004G016082P03LogP6 = N3.frac (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881) (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188597247753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188597247752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463475154697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463475154696 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86280659191 : Int) * 1 < (0 : Int) * 463475154697 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86280659190 rfl
  have hBridge16 : q11EdgeS004G016082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082P03LogY) = N3.frac (86280659191) (463475154697) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86280659191) (463475154697))
  have hInt18 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86280659191 : Int) * (1603473253712809324878509845318870949627013469318159807998116336801646731937287551005466668442422995490299349032604389932 : Int) * (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) = (-138348729325478776751009505443895631125678877713406681541159471625552252645860042373269698997790893280159848080451294914853363665012 : Int) * 463475154697 * 1584775759639370243362143090795951511735283045979146826682275974874705714121126879805778344790159748195656991085540389785 := rfl
  have hBridge22 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0) = N3.frac (-138348729325478776751009505443895631125678877713406681541159471625552252645860042373269698997790893280159848080451294914853363665012) (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-138348729325478776751009505443895631125678877713406681541159471625552252645860042373269698997790893280159848080451294914853363665012 : Int) * (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) = (-276697458650957553502019010887791262251357755426813363082318943251104505291720084746539397995581786560319696160902589829706727330024 : Int) * 1 * 734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) = N3.frac (-276697458650957553502019010887791262251357755426813363082318943251104505291720084746539397995581786560319696160902589829706727330024) (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45534854689451577563495036956523630861223574124802982138193264871515515109720808005365433884945219537523532511821248484867359222807422115530006092460777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86280659191 : Int) * (170200743865520820594574200592057822043176325988455192363150469717826931026300957234057271286445120188856001408797516866093820742881 : Int) * (45534854689451577563495036956523630861223574124802982138193264871515515109720808005365433884945219537523532511821248484867359222807422115530006092460777 : Int) = (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * 463475154697 * 98246592569175137579823677157430812100219504087914899940713067032798283266464818022671083082791261403449521942694972794181245765901603900641 := rfl
  have hBridge32 : ((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) = N3.frac (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271) (45534854689451577563495036956523630861223574124802982138193264871515515109720808005365433884945219537523532511821248484867359222807422115530006092460777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463475154697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86280659191 : Int) * (-86280659191 : Int) * (214809219021408081161809 : Int) = (7444352150433492774481 : Int) * 463475154697 * 463475154697 := rfl
  have hBridge37 : (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) = N3.frac (7444352150433492774481) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082P03LogY ^ 2) = (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogY) := pow_two q11EdgeS004G016082P03LogY
  have hBridge39 : (q11EdgeS004G016082P03LogY ^ 2) = N3.frac (7444352150433492774481) (214809219021408081161809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214809219021408081161809 - (7444352150433492774481 : Int) * 1) * (214809219021408081161809 : Int) = (207364866870974588387328 : Int) * 1 * 214809219021408081161809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2)) = N3.frac (207364866870974588387328) (214809219021408081161809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45534854689451577563495036956523630861223574124802982138193264871515515109720808005365433884945219537523532511821248484867359222807422115530006092460777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214809219021408081161809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43956814906190168003163309115027095531458776717678412908143367545042116292237193603893667875987580123803082588287735911758276586207493729345419486429184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207364866870974588387328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * 214809219021408081161809 * (43956814906190168003163309115027095531458776717678412908143367545042116292237193603893667875987580123803082588287735911758276586207493729345419486429184 : Int) = (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * 45534854689451577563495036956523630861223574124802982138193264871515515109720808005365433884945219537523532511821248484867359222807422115530006092460777 * (207364866870974588387328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))) = N3.frac (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271) (43956814906190168003163309115027095531458776717678412908143367545042116292237193603893667875987580123803082588287735911758276586207493729345419486429184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43956814906190168003163309115027095531458776717678412908143367545042116292237193603893667875987580123803082588287735911758276586207493729345419486429184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * (21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 : Int) = (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * 1 * 43956814906190168003163309115027095531458776717678412908143367545042116292237193603893667875987580123803082588287735911758276586207493729345419486429184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2)))) = N3.frac (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271) (21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G016082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754388991013 : Int) * 274877906944 - (188597247753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G016082P03LogUp - q11EdgeS004G016082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754388991012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188597247753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (754388991012 : Int) = (1 : Int) * 1099511627776 * (188597247753 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082P03LogUp - q11EdgeS004G016082P03LogDown) / q11EdgeS004G016082P03LogDown) = N3.frac (1) (754388991012) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-276697458650957553502019010887791262251357755426813363082318943251104505291720084746539397995581786560319696160902589829706727330024 : Int) * 21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 - (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * 734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145) * (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) = (-9562888629743347228715861690915290824345724058436778126427785943052662658830307865140058057552299355857384298324935656180719705864153515151207562774597317 : Int) * 734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 * 21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) = N3.frac (-9562888629743347228715861690915290824345724058436778126427785943052662658830307865140058057552299355857384298324935656180719705864153515151207562774597317) (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9562888629743347228715861690915290824345724058436778126427785943052662658830307865140058057552299355857384298324935656180719705864153515151207562774597317 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760) * (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 : Int) = (2444103026224519140428726648386547105462606688827868947467719253849060823129855435761745996950128993799644063730685299568510038383859620509364844287759212027462303235659 : Int) * 25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogK : Rat) * L2.lo)) = N3.frac (2444103026224519140428726648386547105462606688827868947467719253849060823129855435761745996950128993799644063730685299568510038383859620509364844287759212027462303235659) (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-276697458650957553502019010887791262251357755426813363082318943251104505291720084746539397995581786560319696160902589829706727330024 : Int) * 21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 + (14685032375515685857435110585044611365073023869729418652859331584775391373001736748508761442041201552939718213727474421850515330947562000469271 : Int) * 734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145) * (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) = (-9562888595820922441274627360240185372892671805118092987352828854947606697999153793506046168497060424742208711034186582470253791389463100662339341690581307 : Int) * 734504190358912812473927806400103343762821320648266439332644504723100716044639138013948043666111893298324690566920382115444553570145 * 21978407453095084001581654557513547765729388358839206454071683772521058146118596801946833937993790061901541294143867955879138293103746864672709743214592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) = N3.frac (-9562888595820922441274627360240185372892671805118092987352828854947606697999153793506046168497060424742208711034186582470253791389463100662339341690581307) (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754388991012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9562888595820922441274627360240185372892671805118092987352828854947606697999153793506046168497060424742208711034186582470253791389463100662339341690581307 : Int) * 754388991012 + (1 : Int) * 25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760) * (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) = (-9562888595787272612193384810568815764560368196024956313722153293603307218394035552320703154375550694188724652098795157216128535489498752352098351642816827 : Int) * 25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 * 754388991012 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogUp - q11EdgeS004G016082P03LogDown) / q11EdgeS004G016082P03LogDown)) = N3.frac (-9562888595787272612193384810568815764560368196024956313722153293603307218394035552320703154375550694188724652098795157216128535489498752352098351642816827) (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9562888595787272612193384810568815764560368196024956313722153293603307218394035552320703154375550694188724652098795157216128535489498752352098351642816827 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760) * (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 : Int) = (2444103029462822765208737539496311653175791950023974724068029344539509012612084468500801491973311158972331292183644947129352908215338416302630188963667314564368923214261 : Int) * 25385060608324822021826811013928147669417443554459283454452794757261822158766979306248593198382827521496280194736167489040404728534827628696979753412853760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogUp - q11EdgeS004G016082P03LogDown) / q11EdgeS004G016082P03LogDown)) + ((q11EdgeS004G016082P03LogK : Rat) * L2.hi)) = N3.frac (2444103029462822765208737539496311653175791950023974724068029344539509012612084468500801491973311158972331292183644947129352908215338416302630188963667314564368923214261) (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1110046173175 : Int) * 2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 ≤ (2444103026224519140428726648386547105462606688827868947467719253849060823129855435761745996950128993799644063730685299568510038383859620509364844287759212027462303235659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266987121096688102246263328050317338478931164887624258314520949325153076042635411911791198236201574180265887279314763160296656685906963296364539054194245117538818064384 rfl
  have hInt115 : (2444103026224519140428726648386547105462606688827868947467719253849060823129855435761745996950128993799644063730685299568510038383859620509364844287759212027462303235659 : Int) * 1099511627776 < ((1110046173175 : Int)+1) * 2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2153920911160851839715674673003316129139767294209215975912926060453997138988700352615395500523147058774930511907407752808064695141221220897912247121805754882461181935615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogK : Rat) * L2.lo))) = N3.frac (1110046173175) 1099511627776 := root129_rdn_cert (1110046173175 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1110046174646 : Int)-1) * 2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 < (2444103029462822765208737539496311653175791950023974724068029344539509012612084468500801491973311158972331292183644947129352908215338416302630188963667314564368923214261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2084669417303878209302906723429864854574187474616039105380289126572063391743964738683833306387141822481203417262828096641643038688956500606901851675907093500466126913535 rfl
  have hInt119 : (2444103029462822765208737539496311653175791950023974724068029344539509012612084468500801491973311158972331292183644947129352908215338416302630188963667314564368923214261 : Int) * 1099511627776 ≤ (1110046174646 : Int) * 2420908032257539941961938001053633467618698459096840234227447009779150215031335764527186698759348632955196399186722515968361351827128184194276786176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336238614953661732659031277623768613044510984480801128847157883207086823287371025843353392372206810473992981923894419326718313138171683587374934500092906499533873086464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogUp - q11EdgeS004G016082P03LogDown) / q11EdgeS004G016082P03LogDown)) + ((q11EdgeS004G016082P03LogK : Rat) * L2.hi))) = N3.frac (1110046174646) 1099511627776 := root129_rup_cert (1110046174646 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082P03LogPositive.lo = N3.frac (1110046173175) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082P03LogPositive.hi = N3.frac (555023087323) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1110046173175 : Int) * 1099511627776 = (1110046173175 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogK : Rat) * L2.lo))) = q11EdgeS004G016082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1110046174646 : Int) * 549755813888 = (555023087323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082P03LogY * q11EdgeS004G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P03LogY) * q11EdgeS004G016082P03LogP6) / ((1 : Rat) - (q11EdgeS004G016082P03LogY ^ 2))))) + ((q11EdgeS004G016082P03LogUp - q11EdgeS004G016082P03LogDown) / q11EdgeS004G016082P03LogDown)) + ((q11EdgeS004G016082P03LogK : Rat) * L2.hi))) = q11EdgeS004G016082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082P03LogValue : QI := ⟨((1110046173175 : Rat) / 1099511627776), ((555023087323 : Rat) / 549755813888)⟩
theorem q11EdgeS004G016082P03LogValue_exact : logI q11EdgeS004G016082P03LogArgument = q11EdgeS004G016082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P03LogArgument q11EdgeS004G016082P03LogK q11EdgeS004G016082P03LogPositive q11EdgeS004G016082P03LogValue q11EdgeS004G016082P03LogK_exact q11EdgeS004G016082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P03LogArgument = N3.frac (1276054604287413759061316687559321) (464958029546735855429133025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt7 : (0 : Int) * 464958029546735855429133025000000 < (1276054604287413759061316687559321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276054604287413759061316687559320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P03LogPositive.lo = N3.frac (1110046173175) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082P03LogPositive.hi = N3.frac (555023087323) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G016082P03LogValue.lo = N3.frac (1110046173175) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082P03LogValue.hi = N3.frac (555023087323) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1110046173175 : Int) * 1099511627776 = (1110046173175 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082P03LogPositive.lo = q11EdgeS004G016082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (555023087323 : Int) * 549755813888 = (555023087323 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G016082P03LogPositive.hi = q11EdgeS004G016082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P03AtanMagnitude : Rat := ((10682575444851713 : Rat) / 5259888476562500)
def q11EdgeS004G016082P03AtanReduced : Rat := ((5259888476562500 : Rat) / 10682575444851713)
def q11EdgeS004G016082P03AtanRatio : Rat := ((-162798491726713 : Rat) / 26625039366265926)
def q11EdgeS004G016082P03AtanDown : Rat := ((-3361475493 : Rat) / 549755813888)
def q11EdgeS004G016082P03AtanUp : Rat := ((-6722950985 : Rat) / 1099511627776)
def q11EdgeS004G016082P03AtanIndex : Nat := 2
theorem q11EdgeS004G016082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P03AtanArgument = q11EdgeS004G016082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P03AtanArgument = N3.frac (10682575444851713) (5259888476562500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5259888476562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5259888476562499 rfl
  have hInt5 : (0 : Int) * 5259888476562500 ≤ (10682575444851713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10682575444851713 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P03AtanMagnitude = N3.frac (10682575444851713) (5259888476562500) := rfl
  have hInt8 : (5259888476562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5259888476562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10682575444851713 : Int) * 5259888476562500 = (10682575444851713 : Int) * 5259888476562500 := rfl
  have hBridge11 : q11EdgeS004G016082P03AtanArgument = q11EdgeS004G016082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P03AtanMagnitude = q11EdgeS004G016082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P03AtanMagnitude = N3.frac (10682575444851713) (5259888476562500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5259888476562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5259888476562499 rfl
  have hInt5 : (1 : Int) * 5259888476562500 < (10682575444851713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5422686968289212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5259888476562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5259888476562500 * (10682575444851713 : Int) = (5259888476562500 : Int) * 1 * (10682575444851713 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P03AtanMagnitude) = N3.frac (5259888476562500) (10682575444851713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P03AtanReduced = N3.frac (5259888476562500) (10682575444851713) := rfl
  have hInt14 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5259888476562500 : Int) * 10682575444851713 = (5259888476562500 : Int) * 10682575444851713 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P03AtanMagnitude) = q11EdgeS004G016082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P03AtanIndex_exact : atIdx q11EdgeS004G016082P03AtanReduced = q11EdgeS004G016082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P03AtanReduced = N3.frac (5259888476562500) (10682575444851713) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10682575444851713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10682575444851712 rfl
  have hInt12 : (1 : Int) * 10682575444851713 ≤ (5259888476562500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31396532367648287 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10682575444851713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10682575444851712 rfl
  have hInt24 : (3 : Int) * 10682575444851713 ≤ (5259888476562500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10031381477944861 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10682575444851713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10682575444851712 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5259888476562500 : Int) * 8 < (5 : Int) * 10682575444851713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11333769411758564 rfl
  have hBridge37 : q11EdgeS004G016082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G016082P03AtanIndex]
theorem q11EdgeS004G016082P03AtanRatio_exact : (q11EdgeS004G016082P03AtanReduced - (q11EdgeS004G016082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P03AtanReduced * ((q11EdgeS004G016082P03AtanIndex : Rat) / 4)) = q11EdgeS004G016082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P03AtanReduced = N3.frac (5259888476562500) (10682575444851713) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G016082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21365150889703426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5259888476562500 : Int) * 2 - (1 : Int) * 10682575444851713) * (21365150889703426 : Int) = (-162798491726713 : Int) * 10682575444851713 * 2 := rfl
  have hBridge16 : (q11EdgeS004G016082P03AtanReduced - ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-162798491726713) (21365150889703426) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5259888476562500 : Int) * (1 : Int) * (10682575444851713 : Int) = (2629944238281250 : Int) * 10682575444851713 * 2 := rfl
  have hBridge22 : (q11EdgeS004G016082P03AtanReduced * ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2629944238281250) (10682575444851713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10682575444851713 + (2629944238281250 : Int) * 1) * (10682575444851713 : Int) = (13312519683132963 : Int) * 1 * 10682575444851713 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P03AtanReduced * ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13312519683132963) (10682575444851713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (21365150889703426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10682575444851713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26625039366265926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13312519683132963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-162798491726713 : Int) * 10682575444851713 * (26625039366265926 : Int) = (-162798491726713 : Int) * 21365150889703426 * (13312519683132963 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P03AtanReduced - ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P03AtanReduced * ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-162798491726713) (26625039366265926) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P03AtanRatio = N3.frac (-162798491726713) (26625039366265926) := rfl
  have hInt35 : (26625039366265926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26625039366265926 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-162798491726713 : Int) * 26625039366265926 = (-162798491726713 : Int) * 26625039366265926 := rfl
  have hBridge38 : ((q11EdgeS004G016082P03AtanReduced - ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P03AtanReduced * ((q11EdgeS004G016082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P03AtanDown_exact : rdn q11EdgeS004G016082P03AtanRatio = q11EdgeS004G016082P03AtanDown := by
  have hBridge1 : q11EdgeS004G016082P03AtanRatio = N3.frac (-162798491726713) (26625039366265926) := rfl
  have hInt2 : 0 < (26625039366265926 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6722950986 : Int) * 26625039366265926 ≤ (-162798491726713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21810442767922748 rfl
  have hInt4 : (-162798491726713 : Int) * 1099511627776 < ((-6722950986 : Int)+1) * 26625039366265926 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4814596598343177 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P03AtanRatio) = N3.frac (-6722950986) 1099511627776 := root129_rdn_cert (-6722950986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6722950986 : Int) * 549755813888 = (-3361475493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P03AtanRatio) = q11EdgeS004G016082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P03AtanUp_exact : rup q11EdgeS004G016082P03AtanRatio = q11EdgeS004G016082P03AtanUp := by
  have hBridge1 : q11EdgeS004G016082P03AtanRatio = N3.frac (-162798491726713) (26625039366265926) := rfl
  have hInt2 : 0 < (26625039366265926 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6722950985 : Int)-1) * 26625039366265926 < (-162798491726713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21810442767922747 rfl
  have hInt4 : (-162798491726713 : Int) * 1099511627776 ≤ (-6722950985 : Int) * 26625039366265926 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4814596598343178 rfl
  have hBridge5 : (rup q11EdgeS004G016082P03AtanRatio) = N3.frac (-6722950985) 1099511627776 := root129_rup_cert (-6722950985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P03AtanUp = N3.frac (-6722950985) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6722950985 : Int) * 1099511627776 = (-6722950985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P03AtanRatio) = q11EdgeS004G016082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P03AtanH0 : Rat := ((970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G016082P03AtanH1 : Rat := ((3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G016082P03AtanH2 : Rat := ((2125681108682041816007800466073895187587549334605164041493322490793929093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G016082P03AtanH3 : Rat := ((1004753158740968786253984153996714505496229750935 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G016082P03AtanH4 : Rat := ((3324444308282819874104543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G016082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P03AtanP1 : Rat := ((11299517490039593049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G016082P03AtanP2 : Rat := ((127679095507710664799317421629529116401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G016082P03AtanP3 : Rat := ((1442712172801812291444127013993790501078476959642591496649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G016082P03AtanP4 : Rat := ((16301951429667101664620529173748260119959394101048421456419152038623807192801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G016082P03AtanP5 : Rat := ((184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G016082P03AtanP6 : Rat := ((2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G016082P03AtanH6_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 6 0 = q11EdgeS004G016082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P03AtanH5_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 5 1 = q11EdgeS004G016082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11299517490039593049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH6)) = q11EdgeS004G016082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P03AtanDown ^ 2) 5 0 q11EdgeS004G016082P03AtanH6 q11EdgeS004G016082P03AtanH5 q11EdgeS004G016082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_852ab9561304b162 : q11EdgeS004G016082P03AtanH4 = N3.frac (3324444308282819874104543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanH4_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 4 2 = q11EdgeS004G016082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH4 = N3.frac (3324444308282819874104543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_852ab9561304b162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11299517490039593049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-11299517490039593049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH5) = N3.frac (-11299517490039593049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-11299517490039593049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324444308282819874104543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH5)) = N3.frac (3324444308282819874104543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324444308282819874104543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324444308282819874104543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH5)) = q11EdgeS004G016082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P03AtanDown ^ 2) 4 1 q11EdgeS004G016082P03AtanH5 q11EdgeS004G016082P03AtanH4 q11EdgeS004G016082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_61f28f0b50332948 : q11EdgeS004G016082P03AtanH3 = N3.frac (1004753158740968786253984153996714505496229750935) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanH3_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 3 3 = q11EdgeS004G016082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH3 = N3.frac (1004753158740968786253984153996714505496229750935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_61f28f0b50332948
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P03AtanH4 = N3.frac (3324444308282819874104543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_852ab9561304b162
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11299517490039593049 : Int) * (3324444308282819874104543 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-4173846289567144435595499390010073889124623 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH4) = N3.frac (-4173846289567144435595499390010073889124623) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-4173846289567144435595499390010073889124623 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004753158740968786253984153996714505496229750935 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH4)) = N3.frac (1004753158740968786253984153996714505496229750935) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004753158740968786253984153996714505496229750935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004753158740968786253984153996714505496229750935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH4)) = q11EdgeS004G016082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P03AtanDown ^ 2) 3 2 q11EdgeS004G016082P03AtanH4 q11EdgeS004G016082P03AtanH3 q11EdgeS004G016082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_038d5fc8821f6beb : q11EdgeS004G016082P03AtanH2 = N3.frac (2125681108682041816007800466073895187587549334605164041493322490793929093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanH2_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 2 4 = q11EdgeS004G016082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH2 = N3.frac (2125681108682041816007800466073895187587549334605164041493322490793929093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_038d5fc8821f6beb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P03AtanH3 = N3.frac (1004753158740968786253984153996714505496229750935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_61f28f0b50332948
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11299517490039593049 : Int) * (1004753158740968786253984153996714505496229750935 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-11353225890366104420867901485730353478445764663003499346994027250815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH3) = N3.frac (-11353225890366104420867901485730353478445764663003499346994027250815) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-11353225890366104420867901485730353478445764663003499346994027250815 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125681108682041816007800466073895187587549334605164041493322490793929093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH3)) = N3.frac (2125681108682041816007800466073895187587549334605164041493322490793929093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125681108682041816007800466073895187587549334605164041493322490793929093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125681108682041816007800466073895187587549334605164041493322490793929093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH3)) = q11EdgeS004G016082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P03AtanDown ^ 2) 2 3 q11EdgeS004G016082P03AtanH3 q11EdgeS004G016082P03AtanH2 q11EdgeS004G016082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c03375c2bf703cf : q11EdgeS004G016082P03AtanH1 = N3.frac (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanH1_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 1 5 = q11EdgeS004G016082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH1 = N3.frac (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c03375c2bf703cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P03AtanH2 = N3.frac (2125681108682041816007800466073895187587549334605164041493322490793929093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_038d5fc8821f6beb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11299517490039593049 : Int) * (2125681108682041816007800466073895187587549334605164041493322490793929093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-24019170865799484545185925749873376132807831182391931363767822858484248922724142653481674557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH2) = N3.frac (-24019170865799484545185925749873376132807831182391931363767822858484248922724142653481674557) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-24019170865799484545185925749873376132807831182391931363767822858484248922724142653481674557 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH2)) = N3.frac (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH2)) = q11EdgeS004G016082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P03AtanDown ^ 2) 1 4 q11EdgeS004G016082P03AtanH2 q11EdgeS004G016082P03AtanH1 q11EdgeS004G016082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b329f33ebab4845 : q11EdgeS004G016082P03AtanH0 = N3.frac (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanH0_exact : hsum (-q11EdgeS004G016082P03AtanDown ^ 2) 0 6 = q11EdgeS004G016082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge8 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (-11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P03AtanH0 = N3.frac (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b329f33ebab4845
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P03AtanH1 = N3.frac (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8c03375c2bf703cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11299517490039593049 : Int) * (3212252195727833780148252555016803364723325174581887654009076739545309681728023279755009881033289 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-12098966622681581312394601417290273951419072437529399489590261823214025939315236718889243032082316380646615060669387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH1) = N3.frac (-12098966622681581312394601417290273951419072437529399489590261823214025939315236718889243032082316380646615060669387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-12098966622681581312394601417290273951419072437529399489590261823214025939315236718889243032082316380646615060669387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH1)) = N3.frac (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P03AtanDown ^ 2)) * q11EdgeS004G016082P03AtanH1)) = q11EdgeS004G016082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P03AtanDown ^ 2) 0 5 q11EdgeS004G016082P03AtanH1 q11EdgeS004G016082P03AtanH0 q11EdgeS004G016082P03AtanH1_exact hBridge33
theorem q11EdgeS004G016082P03AtanP0_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_224b1fba06501121 : q11EdgeS004G016082P03AtanP1 = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanP1_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP1 = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_224b1fba06501121
  have hBridge2 : q11EdgeS004G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge10 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11299517490039593049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03AtanP0 * (q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11299517490039593049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (11299517490039593049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P03AtanP0 * (q11EdgeS004G016082P03AtanDown ^ 2)) = q11EdgeS004G016082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03AtanDown ^ 2) 0 q11EdgeS004G016082P03AtanP0 q11EdgeS004G016082P03AtanP1 q11EdgeS004G016082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1fce4c0fdf74e571 : q11EdgeS004G016082P03AtanP2 = N3.frac (127679095507710664799317421629529116401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanP2_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP2 = N3.frac (127679095507710664799317421629529116401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1fce4c0fdf74e571
  have hBridge2 : q11EdgeS004G016082P03AtanP1 = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_224b1fba06501121
  have hBridge3 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge10 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11299517490039593049 : Int) * (11299517490039593049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (127679095507710664799317421629529116401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03AtanP1 * (q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (127679095507710664799317421629529116401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127679095507710664799317421629529116401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (127679095507710664799317421629529116401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P03AtanP1 * (q11EdgeS004G016082P03AtanDown ^ 2)) = q11EdgeS004G016082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03AtanDown ^ 2) 1 q11EdgeS004G016082P03AtanP1 q11EdgeS004G016082P03AtanP2 q11EdgeS004G016082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db595ffc97447fbe : q11EdgeS004G016082P03AtanP3 = N3.frac (1442712172801812291444127013993790501078476959642591496649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanP3_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP3 = N3.frac (1442712172801812291444127013993790501078476959642591496649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db595ffc97447fbe
  have hBridge2 : q11EdgeS004G016082P03AtanP2 = N3.frac (127679095507710664799317421629529116401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1fce4c0fdf74e571
  have hBridge3 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge10 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127679095507710664799317421629529116401 : Int) * (11299517490039593049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1442712172801812291444127013993790501078476959642591496649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03AtanP2 * (q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (1442712172801812291444127013993790501078476959642591496649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1442712172801812291444127013993790501078476959642591496649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1442712172801812291444127013993790501078476959642591496649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P03AtanP2 * (q11EdgeS004G016082P03AtanDown ^ 2)) = q11EdgeS004G016082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03AtanDown ^ 2) 2 q11EdgeS004G016082P03AtanP2 q11EdgeS004G016082P03AtanP3 q11EdgeS004G016082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_46a98e573ce87a5f : q11EdgeS004G016082P03AtanP4 = N3.frac (16301951429667101664620529173748260119959394101048421456419152038623807192801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanP4_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP4 = N3.frac (16301951429667101664620529173748260119959394101048421456419152038623807192801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46a98e573ce87a5f
  have hBridge2 : q11EdgeS004G016082P03AtanP3 = N3.frac (1442712172801812291444127013993790501078476959642591496649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db595ffc97447fbe
  have hBridge3 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge10 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1442712172801812291444127013993790501078476959642591496649 : Int) * (11299517490039593049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (16301951429667101664620529173748260119959394101048421456419152038623807192801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03AtanP3 * (q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (16301951429667101664620529173748260119959394101048421456419152038623807192801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16301951429667101664620529173748260119959394101048421456419152038623807192801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (16301951429667101664620529173748260119959394101048421456419152038623807192801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P03AtanP3 * (q11EdgeS004G016082P03AtanDown ^ 2)) = q11EdgeS004G016082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03AtanDown ^ 2) 3 q11EdgeS004G016082P03AtanP3 q11EdgeS004G016082P03AtanP4 q11EdgeS004G016082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec06770d5778adf4 : q11EdgeS004G016082P03AtanP5 = N3.frac (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanP5_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP5 = N3.frac (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec06770d5778adf4
  have hBridge2 : q11EdgeS004G016082P03AtanP4 = N3.frac (16301951429667101664620529173748260119959394101048421456419152038623807192801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46a98e573ce87a5f
  have hBridge3 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge10 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16301951429667101664620529173748260119959394101048421456419152038623807192801 : Int) * (11299517490039593049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03AtanP4 * (q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P03AtanP4 * (q11EdgeS004G016082P03AtanDown ^ 2)) = q11EdgeS004G016082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03AtanDown ^ 2) 4 q11EdgeS004G016082P03AtanP4 q11EdgeS004G016082P03AtanP5 q11EdgeS004G016082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b19f329f707ac2f3 : q11EdgeS004G016082P03AtanP6 = N3.frac (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanP6_exact : (q11EdgeS004G016082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P03AtanP6 = N3.frac (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b19f329f707ac2f3
  have hBridge2 : q11EdgeS004G016082P03AtanP5 = N3.frac (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec06770d5778adf4
  have hBridge3 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3361475493 : Int) * (-3361475493 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (11299517490039593049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P03AtanDown ^ 2) = (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanDown) := pow_two q11EdgeS004G016082P03AtanDown
  have hBridge10 : (q11EdgeS004G016082P03AtanDown ^ 2) = N3.frac (11299517490039593049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184204185301299364098738213221719016260532816111193763752352602333495519756646383880241122440249 : Int) * (11299517490039593049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P03AtanP5 * (q11EdgeS004G016082P03AtanDown ^ 2)) = N3.frac (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P03AtanP5 * (q11EdgeS004G016082P03AtanDown ^ 2)) = q11EdgeS004G016082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P03AtanDown ^ 2) 5 q11EdgeS004G016082P03AtanP5 q11EdgeS004G016082P03AtanP6 q11EdgeS004G016082P03AtanP5_exact hBridge19
def q11EdgeS004G016082P03AtanSeries : QI := ⟨((-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893 : Rat) / (5005 * 2 ^ 507)), ((-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G016082P03AtanShifted : QI := ⟨((91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371 : Rat) / (477313995361328125 * 2 ^ 507)), ((18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G016082P03AtanPositive : QI := ⟨((44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567 : Rat) / (95462799072265625 * 2 ^ 507)), ((222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G016082P03AtanValue : QI := ⟨((1224045756095 : Rat) / 1099511627776), ((1224045756097 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_22050fab21f91349 : q11EdgeS004G016082P03AtanSeries.lo = N3.frac (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1227cee3e8d0e7b : q11EdgeS004G016082P03AtanSeries.hi = N3.frac (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanSeries_exact : atser q11EdgeS004G016082P03AtanRatio = q11EdgeS004G016082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P03AtanRatio q11EdgeS004G016082P03AtanDown q11EdgeS004G016082P03AtanUp q11EdgeS004G016082P03AtanH0 q11EdgeS004G016082P03AtanP6 q11EdgeS004G016082P03AtanSeries
    q11EdgeS004G016082P03AtanDown_exact q11EdgeS004G016082P03AtanUp_exact q11EdgeS004G016082P03AtanH0_exact q11EdgeS004G016082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P03AtanDown = N3.frac (-3361475493) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G016082P03AtanUp = N3.frac (-6722950985) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P03AtanH0 = N3.frac (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b329f33ebab4845
  have hBridge7 : q11EdgeS004G016082P03AtanP6 = N3.frac (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b19f329f707ac2f3
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3361475493 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3361475492 rfl
  have hBridge11 : q11EdgeS004G016082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-3361475493 : Int) * (970853333712537286209243153466121353883213356551831076498756359218791370423751954228528631277332239073094667066099276853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-3263499688572044794441097730454404936842402082139251147926377746491871816759327219250056715487585608063024759011686930246381663529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanH0) = N3.frac (-3263499688572044794441097730454404936842402082139251147926377746491871816759327219250056715487585608063024759011686930246381663529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082P03AtanDown) = N3.frac (3361475493) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3361475493) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3361475493 : Int) * (2081418413550526289694209952716593455015744921242422790853034742851088758776333960855043996783468252347601778229201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) = N3.frac (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) / (13 : Rat)) = N3.frac (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-3263499688572044794441097730454404936842402082139251147926377746491871816759327219250056715487585608063024759011686930246381663529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanH0) - (((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) / (13 : Rat))) = N3.frac (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-3263499688572044794441097730454404936842402082139251147926377746491871816759327219250056715487585608063024759011686930246381663529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6996636987829033240059305220053517673479624481895619323397140852771491810994435277797851720624399357810003094840680098471093 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-12822319366411900520062189275334349115648347979735638021905983105626046095229345697714673090841078983179660703991875340178994917577619939043131203266958283 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanH0) + (((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) / (13 : Rat))) = N3.frac (-12822319366411900520062189275334349115648347979735638021905983105626046095229345697714673090841078983179660703991875340178994917577619939043131203266958283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6722950985 : Int) * 549755813888 - (-3361475493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G016082P03AtanUp - q11EdgeS004G016082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-12822319366411900520062189275334349115648347979735638021905983105626046095229345697714673090841078983179660703991875340178994917577619939043131203266958283 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanH0) + (((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P03AtanUp - q11EdgeS004G016082P03AtanDown)) = N3.frac (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082P03AtanSeries.lo = N3.frac (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22050fab21f91349
  have hBridge53 : q11EdgeS004G016082P03AtanSeries.hi = N3.frac (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1227cee3e8d0e7b
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanH0) - (((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) / (13 : Rat))) = q11EdgeS004G016082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082P03AtanDown * q11EdgeS004G016082P03AtanH0) + (((-q11EdgeS004G016082P03AtanDown) * q11EdgeS004G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P03AtanUp - q11EdgeS004G016082P03AtanDown)) = q11EdgeS004G016082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f676a84292e881a3 : q11EdgeS004G016082P03AtanShifted.lo = N3.frac (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e427b8192c282c8 : q11EdgeS004G016082P03AtanShifted.hi = N3.frac (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanShifted_exact : atanS q11EdgeS004G016082P03AtanReduced = q11EdgeS004G016082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P03AtanReduced q11EdgeS004G016082P03AtanRatio q11EdgeS004G016082P03AtanIndex q11EdgeS004G016082P03AtanSeries q11EdgeS004G016082P03AtanShifted
    q11EdgeS004G016082P03AtanIndex_exact q11EdgeS004G016082P03AtanRatio_exact q11EdgeS004G016082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P03AtanSeries.lo = N3.frac (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22050fab21f91349
  have hBridge9 : q11EdgeS004G016082P03AtanSeries.hi = N3.frac (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1227cee3e8d0e7b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-12822319366411900520062189280721759596276703574581303041347191714205356946288972576730471547475127677645375867896221165059782423091322322070454879089699893 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G016082P03AtanSeries.lo) = N3.frac (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-12822319364504631050539296072445568093295467442593092403737259886625792117821510547227255252864744504928589254326966430234824977686052908003722283838493643 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G016082P03AtanSeries.hi) = N3.frac (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P03AtanShifted.lo = N3.frac (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f676a84292e881a3
  have hBridge21 : q11EdgeS004G016082P03AtanShifted.hi = N3.frac (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e427b8192c282c8
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G016082P03AtanSeries.lo) = q11EdgeS004G016082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G016082P03AtanSeries.hi) = q11EdgeS004G016082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a1056d724ac87463 : q11EdgeS004G016082P03AtanPositive.lo = N3.frac (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d4a7a1a105828f8 : q11EdgeS004G016082P03AtanPositive.hi = N3.frac (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P03AtanPositive_exact : atanP q11EdgeS004G016082P03AtanMagnitude = q11EdgeS004G016082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P03AtanMagnitude q11EdgeS004G016082P03AtanReduced q11EdgeS004G016082P03AtanShifted q11EdgeS004G016082P03AtanPositive
    q11EdgeS004G016082P03AtanReduced_exact q11EdgeS004G016082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P03AtanMagnitude = N3.frac (10682575444851713) (5259888476562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5259888476562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5259888476562499 rfl
  have hInt7 : (1 : Int) * 5259888476562500 < (10682575444851713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5422686968289212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P03AtanShifted.lo = N3.frac (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f676a84292e881a3
  have hBridge24 : q11EdgeS004G016082P03AtanShifted.hi = N3.frac (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e427b8192c282c8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (18300568290995845788801193802125341745056113101931129628056215738400143660472490022921667989566302043622390360634059174238765745120759905958578842542653601358595785231777 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P03AtanShifted.hi) = N3.frac (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (91502841454797337553051001686625513215314050352016731766218921882388768967721752844066164325850931425582158563050655332590799332338576074558549965039779173536668998417371 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P03AtanShifted.lo) = N3.frac (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P03AtanPositive.lo = N3.frac (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1056d724ac87463
  have hBridge46 : q11EdgeS004G016082P03AtanPositive.hi = N3.frac (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d4a7a1a105828f8
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P03AtanShifted.hi) = q11EdgeS004G016082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P03AtanShifted.lo) = q11EdgeS004G016082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P03AtanValue_exact : atanI q11EdgeS004G016082P03AtanArgument = q11EdgeS004G016082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P03AtanArgument q11EdgeS004G016082P03AtanMagnitude q11EdgeS004G016082P03AtanPositive q11EdgeS004G016082P03AtanValue
    q11EdgeS004G016082P03AtanMagnitude_exact q11EdgeS004G016082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P03AtanArgument = N3.frac (10682575444851713) (5259888476562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5259888476562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5259888476562499 rfl
  have hInt7 : (0 : Int) * 5259888476562500 ≤ (10682575444851713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10682575444851713 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P03AtanPositive.lo = N3.frac (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1056d724ac87463
  have hBridge10 : q11EdgeS004G016082P03AtanPositive.hi = N3.frac (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d4a7a1a105828f8
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1224045756095 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7537509527900470611557610492595752780079215016060484806438091906128744571523004294476235189744758658967754256758051295992162351894087567966777934784674839329442986196992 rfl
  have hInt13 : (44528676984775901525578603908013000423263745876833862119686249340464377699620559164927197970991118072172631411278519749400093888830336272988642761131974610836187525673567 : Int) * 1099511627776 < ((1224045756095 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32460830297588274650688518493298128462216423266277257555290114386159218443626888643001222847587151269108876246314307481842633470889497374005656832268125160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P03AtanPositive.lo) = N3.frac (1224045756095) 1099511627776 := root129_rdn_cert (1224045756095 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1224045756097 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37687548958861545518521128018316101899536004636308209032298558269054375434489925222293912303070950123461377881006453097065899825866882027426141526285601841973199995142143 rfl
  have hInt17 : (222643384924061399019847945359703416257841397766455574003550794468992281391786698252485364552314916476829886747445537033805414599993713789623427948902951510986558425285669 : Int) * 1099511627776 ≤ (1224045756097 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 162304150168582180792709516911153304311942186775380502776342473192385439641259539465093377883588599516921774634355340792108079288051042682436032308978398158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G016082P03AtanPositive.hi) = N3.frac (1224045756097) 1099511627776 := root129_rup_cert (1224045756097 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P03AtanValue.lo = N3.frac (1224045756095) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P03AtanValue.hi = N3.frac (1224045756097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1224045756095 : Int) * 1099511627776 = (1224045756095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P03AtanPositive.lo) = q11EdgeS004G016082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1224045756097 : Int) * 1099511627776 = (1224045756097 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P03AtanPositive.hi) = q11EdgeS004G016082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P03 : EV := ⟨⟨((43255174373 : Rat) / 549755813888), ((43255174921 : Rat) / 549755813888)⟩, ⟨((1110046173175 : Rat) / 2199023255552), ((555023087323 : Rat) / 1099511627776)⟩, ⟨((1224045756095 : Rat) / 1099511627776), ((1224045756097 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P03AtU_exact : edge q11EdgeS004G016082P03U q11EdgeS004G016082Y = q11EdgeS004G016082P03 := by
  refine q11Edge082_exact q11EdgeS004G016082P03U q11EdgeS004G016082Y q11EdgeS004G016082P03LogArgument q11EdgeS004G016082P03AtanArgument q11EdgeS004G016082P03LogValue q11EdgeS004G016082P03AtanValue q11EdgeS004G016082P03
    q11EdgeS004G016082P03LogArgument_exact q11EdgeS004G016082P03AtanArgument_exact q11EdgeS004G016082P03LogValue_exact q11EdgeS004G016082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P03U = N3.frac (32047726334555139) (21562885464305000) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (21562885464305000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21562885464304999 rfl
  have hInt18 : (0 : Int) * 21562885464305000 ≤ (32047726334555139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32047726334555139 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P03LogValue.lo = N3.frac (1110046173175) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082P03LogValue.hi = N3.frac (555023087323) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1110046173175 : Int) * (2199023255552 : Int) = (1110046173175 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) = N3.frac (1110046173175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (555023087323 : Int) * (1099511627776 : Int) = (555023087323 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) = N3.frac (555023087323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P03AtanValue.lo = N3.frac (1224045756095) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P03AtanValue.hi = N3.frac (1224045756097) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1110046173175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1088977082377 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1088977082377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (47417286592810880189071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32047726334555139 : Int) * (-1088977082377 : Int) * (47417286592810880189071360000 : Int) = (-34899239520620403864451685403 : Int) * 21562885464305000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) - (1 : Rat))) = N3.frac (-34899239520620403864451685403) (47417286592810880189071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1224045756095 : Int) * (9483457318562176037814272 : Int) = (7726013000723187598828125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.lo) = N3.frac (7726013000723187598828125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (47417286592810880189071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (47417286592810880189071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-34899239520620403864451685403 : Int) * 9483457318562176037814272 + (7726013000723187598828125 : Int) * 47417286592810880189071360000) * (47417286592810880189071360000 : Int) = (3730825482995534129688939597 : Int) * 47417286592810880189071360000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.lo)) = N3.frac (3730825482995534129688939597) (47417286592810880189071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((555023087323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544488540453 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) - (1 : Rat)) = N3.frac (-544488540453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32047726334555139 : Int) * (-544488540453 : Int) * (23708643296405440094535680000 : Int) = (-17449619736739099213160537967 : Int) * 21562885464305000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) - (1 : Rat))) = N3.frac (-17449619736739099213160537967) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1224045756097 : Int) * (9483457318562176037814272 : Int) = (7726013000735811331171875 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.hi) = N3.frac (7726013000735811331171875) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-17449619736739099213160537967 : Int) * 9483457318562176037814272 + (7726013000735811331171875 : Int) * 23708643296405440094535680000) * (23708643296405440094535680000 : Int) = (1865412765100429114769149533 : Int) * 23708643296405440094535680000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.hi)) = N3.frac (1865412765100429114769149533) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (47417286592810880189071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (86510348746 : Int) * 47417286592810880189071360000 ≤ (3730825482995534129688939597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23501797893063693360296886272 rfl
  have hInt80 : (3730825482995534129688939597 : Int) * 1099511627776 < ((86510348746 : Int)+1) * 47417286592810880189071360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23915488699747186828774473727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.lo))) = N3.frac (86510348746) 1099511627776 := root129_rdn_cert (86510348746 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23708643296405440094535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((86510349842 : Int)-1) * 23708643296405440094535680000 < (1865412765100429114769149533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187859742080536239153348607 rfl
  have hInt84 : (1865412765100429114769149533 : Int) * 1099511627776 ≤ (86510349842 : Int) * 23708643296405440094535680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21520783554324903855382331392 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.hi))) = N3.frac (86510349842) 1099511627776 := root129_rup_cert (86510349842 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P03.g.lo = N3.frac (43255174373) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (86510348746 : Int) * 549755813888 = (43255174373 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.lo))) = q11EdgeS004G016082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P03.g.hi = N3.frac (43255174921) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (86510349842 : Int) * 549755813888 = (43255174921 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P03AtanValue.hi))) = q11EdgeS004G016082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P03.l.lo = N3.frac (1110046173175) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1110046173175 : Int) * 2199023255552 = (1110046173175 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.lo) = q11EdgeS004G016082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P03.l.hi = N3.frac (555023087323) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (555023087323 : Int) * 1099511627776 = (555023087323 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P03LogValue.hi) = q11EdgeS004G016082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P03.a.lo = N3.frac (1224045756095) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1224045756095 : Int) * 1099511627776 = (1224045756095 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P03AtanValue.lo = q11EdgeS004G016082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P03.a.hi = N3.frac (1224045756097) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1224045756097 : Int) * 1099511627776 = (1224045756097 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P03AtanValue.hi = q11EdgeS004G016082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P03_exact : edge (q11EdgeS004G016082X - pinnedEdge 3) q11EdgeS004G016082Y = q11EdgeS004G016082P03 := by
  rw [q11EdgeS004G016082P03U_exact]
  exact q11EdgeS004G016082P03AtU_exact

end Li2Lean.P0.Q11Data
end
