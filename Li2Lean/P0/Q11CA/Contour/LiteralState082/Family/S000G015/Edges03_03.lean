/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P03U : Rat := ((2226613035527581822551 : Rat) / 1250176682755957401250)
def q11EdgeS000G015082P03LogArgument : Rat := ((4958963787531997611389475934056234852147601 : Rat) / 1562941738106689755827606897504653501562500)
def q11EdgeS000G015082P03AtanArgument : Rat := ((2226613035527581822551 : Rat) / 34032007737500000000)
theorem q11EdgeS000G015082P03U_exact : q11EdgeS000G015082X - pinnedEdge 3 = q11EdgeS000G015082P03U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (20 : Int) * 5000706731023829605000) * (1250176682755957401250 : Int) = (2226613035527581822551 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 3) = N3.frac (2226613035527581822551) (1250176682755957401250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P03U = N3.frac (2226613035527581822551) (1250176682755957401250) := rfl
  have hInt9 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226613035527581822551 : Int) * 1250176682755957401250 = (2226613035527581822551 : Int) * 1250176682755957401250 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 3) = q11EdgeS000G015082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P03LogArgument_exact : q11EdgeS000G015082P03U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P03LogArgument := by
  have hBridge1 : q11EdgeS000G015082P03U = N3.frac (2226613035527581822551) (1250176682755957401250) := rfl
  have hInt2 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226613035527581822551 : Int) * (2226613035527581822551 : Int) * (1562941738106689755827606897504653501562500 : Int) = (4957805609981352351520569684056234852147601 : Int) * 1250176682755957401250 * 1250176682755957401250 := rfl
  have hBridge6 : (q11EdgeS000G015082P03U * q11EdgeS000G015082P03U) = N3.frac (4957805609981352351520569684056234852147601) (1562941738106689755827606897504653501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03U ^ 2) = (q11EdgeS000G015082P03U * q11EdgeS000G015082P03U) := pow_two q11EdgeS000G015082P03U
  have hBridge8 : (q11EdgeS000G015082P03U ^ 2) = N3.frac (4957805609981352351520569684056234852147601) (1562941738106689755827606897504653501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4957805609981352351520569684056234852147601 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 1562941738106689755827606897504653501562500) * (1562941738106689755827606897504653501562500 : Int) = (4958963787531997611389475934056234852147601 : Int) * 1562941738106689755827606897504653501562500 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P03U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (4958963787531997611389475934056234852147601) (1562941738106689755827606897504653501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P03LogArgument = N3.frac (4958963787531997611389475934056234852147601) (1562941738106689755827606897504653501562500) := rfl
  have hInt23 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958963787531997611389475934056234852147601 : Int) * 1562941738106689755827606897504653501562500 = (4958963787531997611389475934056234852147601 : Int) * 1562941738106689755827606897504653501562500 := rfl
  have hBridge26 : ((q11EdgeS000G015082P03U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P03AtanArgument_exact : q11EdgeS000G015082P03U / q11EdgeS000G015082Y = q11EdgeS000G015082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P03U = N3.frac (2226613035527581822551) (1250176682755957401250) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34032007737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226613035527581822551 : Int) * 1000141346204765921 * (34032007737500000000 : Int) = (2226613035527581822551 : Int) * 1250176682755957401250 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P03U / q11EdgeS000G015082Y) = N3.frac (2226613035527581822551) (34032007737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P03AtanArgument = N3.frac (2226613035527581822551) (34032007737500000000) := rfl
  have hInt10 : (34032007737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34032007737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226613035527581822551 : Int) * 34032007737500000000 = (2226613035527581822551 : Int) * 34032007737500000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P03U / q11EdgeS000G015082Y) = q11EdgeS000G015082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P03LogK : Int := 2
def q11EdgeS000G015082P03LogDown : Rat := ((436071784793 : Rat) / 549755813888)
def q11EdgeS000G015082P03LogUp : Rat := ((872143569587 : Rat) / 1099511627776)
def q11EdgeS000G015082P03LogY : Rat := ((-113684029095 : Rat) / 985827598681)
theorem q11EdgeS000G015082P03LogK_exact : logRed q11EdgeS000G015082P03LogArgument = q11EdgeS000G015082P03LogK := by
  have hBridge1 : q11EdgeS000G015082P03LogArgument = N3.frac (4958963787531997611389475934056234852147601) (1562941738106689755827606897504653501562500) := rfl
  have hInt2 : (1562941738106689755827606897504653501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (73750545402652408220967562951031138862401 : Int) * 4958963787531997611389475934056234852147601 + (-233998667413872902419495000300336938158644 : Int) * 1562941738106689755827606897504653501562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P03LogArgument.num = (4958963787531997611389475934056234852147601 : Int) ∧ q11EdgeS000G015082P03LogArgument.den = (1562941738106689755827606897504653501562500 : Nat) := N3.canonical hInt2 (73750545402652408220967562951031138862401) (-233998667413872902419495000300336938158644) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958963787531997611389475934056234852147601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958963787531997611389475934056234852147601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958963787531997611389475934056234852147601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562941738106689755827606897504653501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562941738106689755827606897504653501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562941738106689755827606897504653501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125883476213379511655213795009307003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958963787531997611389475934056234852147601 : Int) * 1 * (3125883476213379511655213795009307003125000 : Int) = (4958963787531997611389475934056234852147601 : Int) * 1562941738106689755827606897504653501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958963787531997611389475934056234852147601) (3125883476213379511655213795009307003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125883476213379511655213795009307003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125883476213379511655213795009307003124999 rfl
  have hInt41 : (4 : Int) * 3125883476213379511655213795009307003125000 < (4958963787531997611389475934056234852147601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373357457742474787547572622131476543942802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958963787531997611389475934056234852147601 : Int) - (Nat.log2 1562941738106689755827606897504653501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G015082P03LogDown_exact : rdn (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK) = q11EdgeS000G015082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogArgument = N3.frac (4958963787531997611389475934056234852147601) (1562941738106689755827606897504653501562500) := rfl
  have hInt10 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958963787531997611389475934056234852147601 : Int) * 1 * (6251766952426759023310427590018614006250000 : Int) = (4958963787531997611389475934056234852147601 : Int) * 1562941738106689755827606897504653501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK) = N3.frac (4958963787531997611389475934056234852147601) (6251766952426759023310427590018614006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251766952426759023310427590018614006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872143569586 : Int) * 6251766952426759023310427590018614006250000 ≤ (4958963787531997611389475934056234852147601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2282647568795260434935453011380351010865376 rfl
  have hInt18 : (4958963787531997611389475934056234852147601 : Int) * 1099511627776 < ((872143569586 : Int)+1) * 6251766952426759023310427590018614006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3969119383631498588374974578638262995384623 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK)) = N3.frac (872143569586) 1099511627776 := root129_rdn_cert (872143569586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P03LogDown = N3.frac (436071784793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872143569586 : Int) * 549755813888 = (436071784793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK)) = q11EdgeS000G015082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P03LogUp_exact : rup (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK) = q11EdgeS000G015082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogArgument = N3.frac (4958963787531997611389475934056234852147601) (1562941738106689755827606897504653501562500) := rfl
  have hInt10 : (1562941738106689755827606897504653501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251766952426759023310427590018614006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958963787531997611389475934056234852147601 : Int) * 1 * (6251766952426759023310427590018614006250000 : Int) = (4958963787531997611389475934056234852147601 : Int) * 1562941738106689755827606897504653501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK) = N3.frac (4958963787531997611389475934056234852147601) (6251766952426759023310427590018614006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251766952426759023310427590018614006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872143569587 : Int)-1) * 6251766952426759023310427590018614006250000 < (4958963787531997611389475934056234852147601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2282647568795260434935453011380351010865375 rfl
  have hInt18 : (4958963787531997611389475934056234852147601 : Int) * 1099511627776 ≤ (872143569587 : Int) * 6251766952426759023310427590018614006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3969119383631498588374974578638262995384624 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK)) = N3.frac (872143569587) 1099511627776 := root129_rup_cert (872143569587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P03LogUp = N3.frac (872143569587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872143569587 : Int) * 1099511627776 = (872143569587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P03LogArgument / pow2z q11EdgeS000G015082P03LogK)) = q11EdgeS000G015082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P03LogY_exact : logCoordinate q11EdgeS000G015082P03LogDown = q11EdgeS000G015082P03LogY := by
  have hBridge1 : q11EdgeS000G015082P03LogDown = N3.frac (436071784793) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436071784793 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113684029095 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P03LogDown - (1 : Rat)) = N3.frac (-113684029095) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436071784793 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985827598681 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P03LogDown + (1 : Rat)) = N3.frac (985827598681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113684029095 : Int) * 549755813888 * (985827598681 : Int) = (-113684029095 : Int) * 549755813888 * (985827598681 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P03LogDown - (1 : Rat)) / (q11EdgeS000G015082P03LogDown + (1 : Rat))) = N3.frac (-113684029095) (985827598681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P03LogDown = ((q11EdgeS000G015082P03LogDown - (1 : Rat)) / (q11EdgeS000G015082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P03LogDown = N3.frac (-113684029095) (985827598681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt23 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113684029095 : Int) * 985827598681 = (-113684029095 : Int) * 985827598681 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P03LogDown = q11EdgeS000G015082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P03LogH0 : Rat := ((9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236 : Rat) / 9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811)
def q11EdgeS000G015082P03LogH1 : Rat := ((9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691 : Rat) / 29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153)
def q11EdgeS000G015082P03LogH2 : Rat := ((10194056871742059305561889880005048572034089466690802534503921486842938016 : Rat) / 50485716363215854580568057465101015642401737738530638091170780954996244455)
def q11EdgeS000G015082P03LogH3 : Rat := ((10498175866352421303075817235616037530501604083031 : Rat) / 72726822654691422600884857736509492877096254758317)
def q11EdgeS000G015082P03LogH4 : Rat := ((10806733123774069981008596 : Rat) / 96213749377793532501036339)
def q11EdgeS000G015082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P03LogP1 : Rat := ((12924058471272806519025 : Rat) / 971856054321146792939761)
def q11EdgeS000G015082P03LogP2 : Rat := ((167031287368878392647372571218372537686950625 : Rat) / 944504190320667825985517632941681725676574737121)
def q11EdgeS000G015082P03LogP3 : Rat := ((2158722124487355316338507760364525251993149086322027000173298140625 : Rat) / 917922115694833719646691953910927557134577049791466147112196017363568081)
def q11EdgeS000G015082P03LogP4 : Rat := ((27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625 : Rat) / 892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641)
def q11EdgeS000G015082P03LogP5 : Rat := ((360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625 : Rat) / 866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801)
def q11EdgeS000G015082P03LogP6 : Rat := ((4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625 : Rat) / 842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561)
theorem q11EdgeS000G015082P03LogH6_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 6 0 = q11EdgeS000G015082P03LogH6 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P03LogH5_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 5 1 = q11EdgeS000G015082P03LogH5 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12924058471272806519025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971856054321146792939761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH6)) = q11EdgeS000G015082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 5 0 q11EdgeS000G015082P03LogH6 q11EdgeS000G015082P03LogH5 q11EdgeS000G015082P03LogH6_exact hBridge32
theorem q11EdgeS000G015082P03LogH4_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 4 2 = q11EdgeS000G015082P03LogH4 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH4 = N3.frac (10806733123774069981008596) (96213749377793532501036339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10690416597532614722337371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12924058471272806519025 : Int) * (1 : Int) * (10690416597532614722337371 : Int) = (12924058471272806519025 : Int) * 971856054321146792939761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH5) = N3.frac (12924058471272806519025) (10690416597532614722337371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10690416597532614722337371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96213749377793532501036339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10690416597532614722337371 + (12924058471272806519025 : Int) * 9) * (96213749377793532501036339 : Int) = (10806733123774069981008596 : Int) * 9 * 10690416597532614722337371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH5)) = N3.frac (10806733123774069981008596) (96213749377793532501036339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96213749377793532501036339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96213749377793532501036339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10806733123774069981008596 : Int) * 96213749377793532501036339 = (10806733123774069981008596 : Int) * 96213749377793532501036339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH5)) = q11EdgeS000G015082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 4 1 q11EdgeS000G015082P03LogH5 q11EdgeS000G015082P03LogH4 q11EdgeS000G015082P03LogH5_exact hBridge32
theorem q11EdgeS000G015082P03LogH3_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 3 3 = q11EdgeS000G015082P03LogH3 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH3 = N3.frac (10498175866352421303075817235616037530501604083031) (72726822654691422600884857736509492877096254758317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P03LogH4 = N3.frac (10806733123774069981008596) (96213749377793532501036339) := rfl
  have hInt19 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96213749377793532501036339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10389546093527346085840693962358498982442322108331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12924058471272806519025 : Int) * (10806733123774069981008596 : Int) * (10389546093527346085840693962358498982442322108331 : Int) = (15518538975010745319303324751076935437040282100 : Int) * 971856054321146792939761 * 96213749377793532501036339 := rfl
  have hBridge23 : ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH4) = N3.frac (15518538975010745319303324751076935437040282100) (10389546093527346085840693962358498982442322108331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10389546093527346085840693962358498982442322108331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72726822654691422600884857736509492877096254758317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10389546093527346085840693962358498982442322108331 + (15518538975010745319303324751076935437040282100 : Int) * 7) * (72726822654691422600884857736509492877096254758317 : Int) = (10498175866352421303075817235616037530501604083031 : Int) * 7 * 10389546093527346085840693962358498982442322108331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH4)) = N3.frac (10498175866352421303075817235616037530501604083031) (72726822654691422600884857736509492877096254758317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72726822654691422600884857736509492877096254758317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72726822654691422600884857736509492877096254758317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10498175866352421303075817235616037530501604083031 : Int) * 72726822654691422600884857736509492877096254758317 = (10498175866352421303075817235616037530501604083031 : Int) * 72726822654691422600884857736509492877096254758317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH4)) = q11EdgeS000G015082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 3 2 q11EdgeS000G015082P03LogH4 q11EdgeS000G015082P03LogH3 q11EdgeS000G015082P03LogH4_exact hBridge32
theorem q11EdgeS000G015082P03LogH2_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 2 4 = q11EdgeS000G015082P03LogH2 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH2 = N3.frac (10194056871742059305561889880005048572034089466690802534503921486842938016) (50485716363215854580568057465101015642401737738530638091170780954996244455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P03LogH3 = N3.frac (10498175866352421303075817235616037530501604083031) (72726822654691422600884857736509492877096254758317) := rfl
  have hInt19 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72726822654691422600884857736509492877096254758317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10097143272643170916113611493020203128480347547706127618234156190999248891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12924058471272806519025 : Int) * (10498175866352421303075817235616037530501604083031 : Int) * (10097143272643170916113611493020203128480347547706127618234156190999248891 : Int) = (19382719819777677889655677396969088710748383796934983253953059168737825 : Int) * 971856054321146792939761 * 72726822654691422600884857736509492877096254758317 := rfl
  have hBridge23 : ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH3) = N3.frac (19382719819777677889655677396969088710748383796934983253953059168737825) (10097143272643170916113611493020203128480347547706127618234156190999248891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10097143272643170916113611493020203128480347547706127618234156190999248891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50485716363215854580568057465101015642401737738530638091170780954996244455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10097143272643170916113611493020203128480347547706127618234156190999248891 + (19382719819777677889655677396969088710748383796934983253953059168737825 : Int) * 5) * (50485716363215854580568057465101015642401737738530638091170780954996244455 : Int) = (10194056871742059305561889880005048572034089466690802534503921486842938016 : Int) * 5 * 10097143272643170916113611493020203128480347547706127618234156190999248891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH3)) = N3.frac (10194056871742059305561889880005048572034089466690802534503921486842938016) (50485716363215854580568057465101015642401737738530638091170780954996244455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50485716363215854580568057465101015642401737738530638091170780954996244455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50485716363215854580568057465101015642401737738530638091170780954996244455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10194056871742059305561889880005048572034089466690802534503921486842938016 : Int) * 50485716363215854580568057465101015642401737738530638091170780954996244455 = (10194056871742059305561889880005048572034089466690802534503921486842938016 : Int) * 50485716363215854580568057465101015642401737738530638091170780954996244455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH3)) = q11EdgeS000G015082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 2 3 q11EdgeS000G015082P03LogH3 q11EdgeS000G015082P03LogH2 q11EdgeS000G015082P03LogH3_exact hBridge32
theorem q11EdgeS000G015082P03LogH1_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 1 5 = q11EdgeS000G015082P03LogH1 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH1 = N3.frac (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691) (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P03LogH2 = N3.frac (10194056871742059305561889880005048572034089466690802534503921486842938016) (50485716363215854580568057465101015642401737738530638091170780954996244455) := rfl
  have hInt19 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50485716363215854580568057465101015642401737738530638091170780954996244455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9812969820866303416444376640755669536538977860454240500892175218922558506376833025963852809055051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12924058471272806519025 : Int) * (10194056871742059305561889880005048572034089466690802534503921486842938016 : Int) * (9812969820866303416444376640755669536538977860454240500892175218922558506376833025963852809055051 : Int) = (26349717413974945452990870481056773904005635984623961148977402560034610077650051558609759950880 : Int) * 971856054321146792939761 * 50485716363215854580568057465101015642401737738530638091170780954996244455 := rfl
  have hBridge23 : ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH2) = N3.frac (26349717413974945452990870481056773904005635984623961148977402560034610077650051558609759950880) (9812969820866303416444376640755669536538977860454240500892175218922558506376833025963852809055051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9812969820866303416444376640755669536538977860454240500892175218922558506376833025963852809055051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9812969820866303416444376640755669536538977860454240500892175218922558506376833025963852809055051 + (26349717413974945452990870481056773904005635984623961148977402560034610077650051558609759950880 : Int) * 3) * (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 : Int) = (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691 : Int) * 3 * 9812969820866303416444376640755669536538977860454240500892175218922558506376833025963852809055051 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH2)) = N3.frac (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691) (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691 : Int) * 29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 = (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691 : Int) * 29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH2)) = q11EdgeS000G015082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 1 4 q11EdgeS000G015082P03LogH2 q11EdgeS000G015082P03LogH1 q11EdgeS000G015082P03LogH2_exact hBridge32
theorem q11EdgeS000G015082P03LogH0_exact : hsum (q11EdgeS000G015082P03LogY ^ 2) 0 6 = q11EdgeS000G015082P03LogH0 := by
  have hBridge1 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt2 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge6 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge8 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P03LogH0 = N3.frac (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236) (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P03LogH1 = N3.frac (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691) (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153) := rfl
  have hInt19 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12924058471272806519025 : Int) * (9892018973108228252803349252198839858250994768408112384339107426602662336609783180639682088907691 : Int) * (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) = (42615010535796908604209188744761457017918303503231475451150250751168564581613773243689198089721574483019336248753440425 : Int) * 971856054321146792939761 * 29438909462598910249333129922267008609616933581362721502676525656767675519130499077891558427165153 := rfl
  have hBridge23 : ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH1) = N3.frac (42615010535796908604209188744761457017918303503231475451150250751168564581613773243689198089721574483019336248753440425) (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 + (42615010535796908604209188744761457017918303503231475451150250751168564581613773243689198089721574483019336248753440425 : Int) * 1) * (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) = (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236 : Int) * 1 * 9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH1)) = N3.frac (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236) (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236 : Int) * 9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 = (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236 : Int) * 9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P03LogY ^ 2) * q11EdgeS000G015082P03LogH1)) = q11EdgeS000G015082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 0 5 q11EdgeS000G015082P03LogH1 q11EdgeS000G015082P03LogH0 q11EdgeS000G015082P03LogH1_exact hBridge32
theorem q11EdgeS000G015082P03LogP0_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P03LogP0 := by
  have hBridge1 : q11EdgeS000G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P03LogP1_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P03LogP1 := by
  have hBridge1 : q11EdgeS000G015082P03LogP1 = N3.frac (12924058471272806519025) (971856054321146792939761) := rfl
  have hBridge2 : q11EdgeS000G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt4 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge8 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge10 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12924058471272806519025 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 1 * 971856054321146792939761 := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogP0 * (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12924058471272806519025 : Int) * 971856054321146792939761 = (12924058471272806519025 : Int) * 971856054321146792939761 := rfl
  have hBridge19 : (q11EdgeS000G015082P03LogP0 * (q11EdgeS000G015082P03LogY ^ 2)) = q11EdgeS000G015082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 0 q11EdgeS000G015082P03LogP0 q11EdgeS000G015082P03LogP1 q11EdgeS000G015082P03LogP0_exact hBridge19
theorem q11EdgeS000G015082P03LogP2_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P03LogP2 := by
  have hBridge1 : q11EdgeS000G015082P03LogP2 = N3.frac (167031287368878392647372571218372537686950625) (944504190320667825985517632941681725676574737121) := rfl
  have hBridge2 : q11EdgeS000G015082P03LogP1 = N3.frac (12924058471272806519025) (971856054321146792939761) := rfl
  have hBridge3 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt4 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge8 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge10 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge9.trans hBridge8
  have hInt11 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944504190320667825985517632941681725676574737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12924058471272806519025 : Int) * (12924058471272806519025 : Int) * (944504190320667825985517632941681725676574737121 : Int) = (167031287368878392647372571218372537686950625 : Int) * 971856054321146792939761 * 971856054321146792939761 := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogP1 * (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (167031287368878392647372571218372537686950625) (944504190320667825985517632941681725676574737121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944504190320667825985517632941681725676574737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944504190320667825985517632941681725676574737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167031287368878392647372571218372537686950625 : Int) * 944504190320667825985517632941681725676574737121 = (167031287368878392647372571218372537686950625 : Int) * 944504190320667825985517632941681725676574737121 := rfl
  have hBridge19 : (q11EdgeS000G015082P03LogP1 * (q11EdgeS000G015082P03LogY ^ 2)) = q11EdgeS000G015082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 1 q11EdgeS000G015082P03LogP1 q11EdgeS000G015082P03LogP2 q11EdgeS000G015082P03LogP1_exact hBridge19
theorem q11EdgeS000G015082P03LogP3_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P03LogP3 := by
  have hBridge1 : q11EdgeS000G015082P03LogP3 = N3.frac (2158722124487355316338507760364525251993149086322027000173298140625) (917922115694833719646691953910927557134577049791466147112196017363568081) := rfl
  have hBridge2 : q11EdgeS000G015082P03LogP2 = N3.frac (167031287368878392647372571218372537686950625) (944504190320667825985517632941681725676574737121) := rfl
  have hBridge3 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt4 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge8 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge10 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge9.trans hBridge8
  have hInt11 : (944504190320667825985517632941681725676574737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917922115694833719646691953910927557134577049791466147112196017363568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167031287368878392647372571218372537686950625 : Int) * (12924058471272806519025 : Int) * (917922115694833719646691953910927557134577049791466147112196017363568081 : Int) = (2158722124487355316338507760364525251993149086322027000173298140625 : Int) * 944504190320667825985517632941681725676574737121 * 971856054321146792939761 := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogP2 * (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (2158722124487355316338507760364525251993149086322027000173298140625) (917922115694833719646691953910927557134577049791466147112196017363568081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917922115694833719646691953910927557134577049791466147112196017363568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917922115694833719646691953910927557134577049791466147112196017363568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2158722124487355316338507760364525251993149086322027000173298140625 : Int) * 917922115694833719646691953910927557134577049791466147112196017363568081 = (2158722124487355316338507760364525251993149086322027000173298140625 : Int) * 917922115694833719646691953910927557134577049791466147112196017363568081 := rfl
  have hBridge19 : (q11EdgeS000G015082P03LogP2 * (q11EdgeS000G015082P03LogY ^ 2)) = q11EdgeS000G015082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 2 q11EdgeS000G015082P03LogP2 q11EdgeS000G015082P03LogP3 q11EdgeS000G015082P03LogP2_exact hBridge19
theorem q11EdgeS000G015082P03LogP4_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P03LogP4 := by
  have hBridge1 : q11EdgeS000G015082P03LogP4 = N3.frac (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625) (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641) := rfl
  have hBridge2 : q11EdgeS000G015082P03LogP3 = N3.frac (2158722124487355316338507760364525251993149086322027000173298140625) (917922115694833719646691953910927557134577049791466147112196017363568081) := rfl
  have hBridge3 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt4 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge8 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge10 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge9.trans hBridge8
  have hInt11 : (917922115694833719646691953910927557134577049791466147112196017363568081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2158722124487355316338507760364525251993149086322027000173298140625 : Int) * (12924058471272806519025 : Int) * (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 : Int) = (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625 : Int) * 917922115694833719646691953910927557134577049791466147112196017363568081 * 971856054321146792939761 := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogP3 * (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625) (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625 : Int) * 892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 = (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625 : Int) * 892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 := rfl
  have hBridge19 : (q11EdgeS000G015082P03LogP3 * (q11EdgeS000G015082P03LogY ^ 2)) = q11EdgeS000G015082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 3 q11EdgeS000G015082P03LogP3 q11EdgeS000G015082P03LogP4 q11EdgeS000G015082P03LogP3_exact hBridge19
theorem q11EdgeS000G015082P03LogP5_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P03LogP5 := by
  have hBridge1 : q11EdgeS000G015082P03LogP5 = N3.frac (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625) (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801) := rfl
  have hBridge2 : q11EdgeS000G015082P03LogP4 = N3.frac (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625) (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641) := rfl
  have hBridge3 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt4 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge8 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge10 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge9.trans hBridge8
  have hInt11 : (892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27899450960104834476835224040317016641583463082139065230867803728452421021872411187890625 : Int) * (12924058471272806519025 : Int) * (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 : Int) = (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625 : Int) * 892088165533300310585852421886879048776270714586749136444743201720232591488803002360350255368641 * 971856054321146792939761 := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogP4 * (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625) (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625 : Int) * 866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 = (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625 : Int) * 866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 := rfl
  have hBridge19 : (q11EdgeS000G015082P03LogP4 * (q11EdgeS000G015082P03LogY ^ 2)) = q11EdgeS000G015082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 4 q11EdgeS000G015082P03LogP4 q11EdgeS000G015082P03LogP5 q11EdgeS000G015082P03LogP4_exact hBridge19
theorem q11EdgeS000G015082P03LogP6_exact : (q11EdgeS000G015082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P03LogP6 := by
  have hBridge1 : q11EdgeS000G015082P03LogP6 = N3.frac (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625) (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561) := rfl
  have hBridge2 : q11EdgeS000G015082P03LogP5 = N3.frac (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625) (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801) := rfl
  have hBridge3 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hInt4 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge8 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge10 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge9.trans hBridge8
  have hInt11 : (866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360574135524803121167530024572141208921049608467698535424461565494471349143294633423363750536586281638681640625 : Int) * (12924058471272806519025 : Int) * (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 : Int) = (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625 : Int) * 866981284661783298823474993408315485769853036765384463903214750955908778037211965299565773778563668411798950885161434801 * 971856054321146792939761 := rfl
  have hBridge15 : (q11EdgeS000G015082P03LogP5 * (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625) (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625 : Int) * 842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 = (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625 : Int) * 842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 := rfl
  have hBridge19 : (q11EdgeS000G015082P03LogP5 * (q11EdgeS000G015082P03LogY ^ 2)) = q11EdgeS000G015082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03LogY ^ 2) 5 q11EdgeS000G015082P03LogP5 q11EdgeS000G015082P03LogP6 q11EdgeS000G015082P03LogP5_exact hBridge19
def q11EdgeS000G015082P03LogPositive : QI := ⟨((634762922639 : Rat) / 549755813888), ((1269525845283 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082P03LogPositive_exact : logPos q11EdgeS000G015082P03LogArgument q11EdgeS000G015082P03LogK = q11EdgeS000G015082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P03LogArgument q11EdgeS000G015082P03LogK q11EdgeS000G015082P03LogDown q11EdgeS000G015082P03LogUp q11EdgeS000G015082P03LogY q11EdgeS000G015082P03LogH0 q11EdgeS000G015082P03LogP6 q11EdgeS000G015082P03LogPositive
    q11EdgeS000G015082P03LogDown_exact q11EdgeS000G015082P03LogUp_exact q11EdgeS000G015082P03LogY_exact q11EdgeS000G015082P03LogH0_exact q11EdgeS000G015082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03LogDown = N3.frac (436071784793) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082P03LogUp = N3.frac (872143569587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P03LogY = N3.frac (-113684029095) (985827598681) := rfl
  have hBridge7 : q11EdgeS000G015082P03LogH0 = N3.frac (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236) (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811) := rfl
  have hBridge8 : q11EdgeS000G015082P03LogP6 = N3.frac (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625) (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436071784793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436071784792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985827598681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985827598680 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113684029095 : Int) * 1 < (0 : Int) * 985827598681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113684029094 rfl
  have hBridge16 : q11EdgeS000G015082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082P03LogY) = N3.frac (113684029095) (985827598681) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113684029095) (985827598681))
  have hInt18 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113684029095 : Int) * (9579409141815413195662434116236231800486301707922460578386512511266165122990945391538912709653921927012807795985529223236 : Int) * (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) = (-1089025827591052414855135087868720387899648958512405200397282816486364231131176889313265919308961747731382507916461728413334174051420 : Int) * 985827598681 * 9536794131279616287058224927491470343468383404419229102935362260514996558409331618295223511564200352529788459736775782811 := rfl
  have hBridge22 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0) = N3.frac (-1089025827591052414855135087868720387899648958512405200397282816486364231131176889313265919308961747731382507916461728413334174051420) (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1089025827591052414855135087868720387899648958512405200397282816486364231131176889313265919308961747731382507916461728413334174051420 : Int) * (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) = (-2178051655182104829710270175737440775799297917024810400794565632972728462262353778626531838617923495462765015832923456826668348102840 : Int) * 1 * 9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) = N3.frac (-2178051655182104829710270175737440775799297917024810400794565632972728462262353778626531838617923495462765015832923456826668348102840) (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830639614257364790292829714394572200392185611001550079979742617860896568997226559557651700388833397051595657366402251484299913704756978205704272310935842041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113684029095 : Int) * (4660081210751200783495425955252588901624970520724699406362218077744981754079644381586441634300890012525049798192125995544082275390625 : Int) * (830639614257364790292829714394572200392185611001550079979742617860896568997226559557651700388833397051595657366402251484299913704756978205704272310935842041 : Int) = (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * 985827598681 * 842581010481679700505610960132860001898331872130025391173107862691433917945924720841987389254890777534324047058710538794753884325248503522022561 := rfl
  have hBridge32 : ((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) = N3.frac (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375) (830639614257364790292829714394572200392185611001550079979742617860896568997226559557651700388833397051595657366402251484299913704756978205704272310935842041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985827598681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113684029095 : Int) * (-113684029095 : Int) * (971856054321146792939761 : Int) = (12924058471272806519025 : Int) * 985827598681 * 985827598681 := rfl
  have hBridge37 : (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) = N3.frac (12924058471272806519025) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082P03LogY ^ 2) = (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogY) := pow_two q11EdgeS000G015082P03LogY
  have hBridge39 : (q11EdgeS000G015082P03LogY ^ 2) = N3.frac (12924058471272806519025) (971856054321146792939761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971856054321146792939761 - (12924058471272806519025 : Int) * 1) * (971856054321146792939761 : Int) = (958931995849873986420736 : Int) * 1 * 971856054321146792939761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2)) = N3.frac (958931995849873986420736) (971856054321146792939761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (830639614257364790292829714394572200392185611001550079979742617860896568997226559557651700388833397051595657366402251484299913704756978205704272310935842041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971856054321146792939761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (819593498018765687128334649066786222378529216413470311527425892778366427532902866799800537244833242090186546859430787155570314705335677617776998774279766016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958931995849873986420736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * 971856054321146792939761 * (819593498018765687128334649066786222378529216413470311527425892778366427532902866799800537244833242090186546859430787155570314705335677617776998774279766016 : Int) = (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * 830639614257364790292829714394572200392185611001550079979742617860896568997226559557651700388833397051595657366402251484299913704756978205704272310935842041 * (958931995849873986420736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))) = N3.frac (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375) (819593498018765687128334649066786222378529216413470311527425892778366427532902866799800537244833242090186546859430787155570314705335677617776998774279766016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (819593498018765687128334649066786222378529216413470311527425892778366427532902866799800537244833242090186546859430787155570314705335677617776998774279766016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * (409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 : Int) = (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * 1 * 819593498018765687128334649066786222378529216413470311527425892778366427532902866799800537244833242090186546859430787155570314705335677617776998774279766016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2)))) = N3.frac (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375) (409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G015082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G015082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872143569587 : Int) * 549755813888 - (436071784793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G015082P03LogUp - q11EdgeS000G015082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872143569586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436071784793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872143569586 : Int) = (1 : Int) * 1099511627776 * (436071784793 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082P03LogUp - q11EdgeS000G015082P03LogDown) / q11EdgeS000G015082P03LogDown) = N3.frac (1) (872143569586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2178051655182104829710270175737440775799297917024810400794565632972728462262353778626531838617923495462765015832923456826668348102840 : Int) * 409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 - (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * 9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291) * (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) = (-1044301710389776202623980315853108526978783881031678200216396770415709115574834678258481179604463448797034487348658997188111531949486357186967049178710823245 : Int) * 9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 * 409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) = N3.frac (-1044301710389776202623980315853108526978783881031678200216396770415709115574834678258481179604463448797034487348658997188111531949486357186967049178710823245) (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1044301710389776202623980315853108526978783881031678200216396770415709115574834678258481179604463448797034487348658997188111531949486357186967049178710823245 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088) * (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 : Int) = (2481835572975587813813463290157140037358718712035138270532748487830312294356274366472038315567644180495542305121775096111103182401145810441621973091597533212957110516865871 : Int) * 4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogK : Rat) * L2.lo)) = N3.frac (2481835572975587813813463290157140037358718712035138270532748487830312294356274366472038315567644180495542305121775096111103182401145810441621973091597533212957110516865871) (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2178051655182104829710270175737440775799297917024810400794565632972728462262353778626531838617923495462765015832923456826668348102840 : Int) * 409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 + (529776807948102336677080800096353484766407241456584027798011628059095477721034426823526313011381730168292675673997530077339289750581614990234375 : Int) * 9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291) * (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) = (-1044301710378121112849122064446212749376664104366817240904351921804152859757534577748618422214345869910784089284956558323283586287784892812454253648925666995 : Int) * 9401634857554437594033707057899291549811362704423640309967957945642330999565650746326187881337508067700415020783211323313882126072291 * 409796749009382843564167324533393111189264608206735155763712946389183213766451433399900268622416621045093273429715393577785157352667838808888499387139883008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) = N3.frac (-1044301710378121112849122064446212749376664104366817240904351921804152859757534577748618422214345869910784089284956558323283586287784892812454253648925666995) (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872143569586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1044301710378121112849122064446212749376664104366817240904351921804152859757534577748618422214345869910784089284956558323283586287784892812454253648925666995 : Int) * 872143569586 + (1 : Int) * 4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088) * (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) = (-1044301710372952509426129433661438644220142909401312094307911134647598660437926621607006715313810961866150985171176150458977531511530172034946485485495889587 : Int) * 4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 * 872143569586 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogUp - q11EdgeS000G015082P03LogDown) / q11EdgeS000G015082P03LogDown)) = N3.frac (-1044301710372952509426129433661438644220142909401312094307911134647598660437926621607006715313810961866150985171176150458977531511530172034946485485495889587) (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1044301710372952509426129433661438644220142909401312094307911134647598660437926621607006715313810961866150985171176150458977531511530172034946485485495889587 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088) * (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 : Int) = (2481835572983609975872706688189269470664961012435920261706802374791609629296092625459482475549140237274298116854628037811144978347939330325126762994748867075164307222930609 : Int) * 4507764239103211279205840569867324223081910690274086713400842410281015351430965767398902954846582831496026007726869329355636730879346226897773493258538713088 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogUp - q11EdgeS000G015082P03LogDown) / q11EdgeS000G015082P03LogDown)) + ((q11EdgeS000G015082P03LogK : Rat) * L2.hi)) = N3.frac (2481835572983609975872706688189269470664961012435920261706802374791609629296092625459482475549140237274298116854628037811144978347939330325126762994748867075164307222930609) (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269525845278 : Int) * 2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 ≤ (2481835572975587813813463290157140037358718712035138270532748487830312294356274366472038315567644180495542305121775096111103182401145810441621973091597533212957110516865871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1038045898765231670617593401935108014490889719845807631568174587801790270642709797856535615643658366850952100698767717832921881253744654812888620659863838872722525070032896 rfl
  have hInt115 : (2481835572975587813813463290157140037358718712035138270532748487830312294356274366472038315567644180495542305121775096111103182401145810441621973091597533212957110516865871 : Int) * 1099511627776 < ((1269525845278 : Int)+1) * 2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111423590858415675500303903490213670862346807727819226857367485582025185476334395124661243166090679234417966767428976233906241304537351878936050731880161127277474929967103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogK : Rat) * L2.lo))) = N3.frac (1269525845278) 1099511627776 := root129_rdn_cert (1269525845278 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269525845283 : Int)-1) * 2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 < (2481835572983609975872706688189269470664961012435920261706802374791609629296092625459482475549140237274298116854628037811144978347939330325126762994748867075164307222930609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260628404312219003434112542300722488608527908641754787421941346676781383057602913091435608939783836918809015876964730258991525901590066352402421993951577339788014684995583 rfl
  have hInt119 : (2481835572983609975872706688189269470664961012435920261706802374791609629296092625459482475549140237274298116854628037811144978347939330325126762994748867075164307222930609 : Int) * 1099511627776 ≤ (1269525845283 : Int) * 2149469489623647346117897305425321685353236527573626858425542073383815456119044192981196858809749046085370067466196694066828122558282006691824671391744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 888841085311428342683784763124599196744708618931872071003600726707034073061441279889761249869965209166561051589231963807836596656691940339422249397792422660211985315004416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogUp - q11EdgeS000G015082P03LogDown) / q11EdgeS000G015082P03LogDown)) + ((q11EdgeS000G015082P03LogK : Rat) * L2.hi))) = N3.frac (1269525845283) 1099511627776 := root129_rup_cert (1269525845283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082P03LogPositive.lo = N3.frac (634762922639) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G015082P03LogPositive.hi = N3.frac (1269525845283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269525845278 : Int) * 549755813888 = (634762922639 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogK : Rat) * L2.lo))) = q11EdgeS000G015082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269525845283 : Int) * 1099511627776 = (1269525845283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082P03LogY * q11EdgeS000G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P03LogY) * q11EdgeS000G015082P03LogP6) / ((1 : Rat) - (q11EdgeS000G015082P03LogY ^ 2))))) + ((q11EdgeS000G015082P03LogUp - q11EdgeS000G015082P03LogDown) / q11EdgeS000G015082P03LogDown)) + ((q11EdgeS000G015082P03LogK : Rat) * L2.hi))) = q11EdgeS000G015082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082P03LogValue : QI := ⟨((634762922639 : Rat) / 549755813888), ((1269525845283 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G015082P03LogValue_exact : logI q11EdgeS000G015082P03LogArgument = q11EdgeS000G015082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P03LogArgument q11EdgeS000G015082P03LogK q11EdgeS000G015082P03LogPositive q11EdgeS000G015082P03LogValue q11EdgeS000G015082P03LogK_exact q11EdgeS000G015082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03LogArgument = N3.frac (4958963787531997611389475934056234852147601) (1562941738106689755827606897504653501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562941738106689755827606897504653501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562941738106689755827606897504653501562499 rfl
  have hInt7 : (0 : Int) * 1562941738106689755827606897504653501562500 < (4958963787531997611389475934056234852147601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958963787531997611389475934056234852147600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P03LogPositive.lo = N3.frac (634762922639) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G015082P03LogPositive.hi = N3.frac (1269525845283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G015082P03LogValue.lo = N3.frac (634762922639) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G015082P03LogValue.hi = N3.frac (1269525845283) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634762922639 : Int) * 549755813888 = (634762922639 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G015082P03LogPositive.lo = q11EdgeS000G015082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269525845283 : Int) * 1099511627776 = (1269525845283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G015082P03LogPositive.hi = q11EdgeS000G015082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P03AtanMagnitude : Rat := ((2226613035527581822551 : Rat) / 34032007737500000000)
def q11EdgeS000G015082P03AtanReduced : Rat := ((34032007737500000000 : Rat) / 2226613035527581822551)
def q11EdgeS000G015082P03AtanRatio : Rat := ((34032007737500000000 : Rat) / 2226613035527581822551)
def q11EdgeS000G015082P03AtanDown : Rat := ((4201289989 : Rat) / 274877906944)
def q11EdgeS000G015082P03AtanUp : Rat := ((16805159957 : Rat) / 1099511627776)
def q11EdgeS000G015082P03AtanIndex : Nat := 0
theorem q11EdgeS000G015082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P03AtanArgument = q11EdgeS000G015082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P03AtanArgument = N3.frac (2226613035527581822551) (34032007737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34032007737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34032007737499999999 rfl
  have hInt5 : (0 : Int) * 34032007737500000000 ≤ (2226613035527581822551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226613035527581822551 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P03AtanMagnitude = N3.frac (2226613035527581822551) (34032007737500000000) := rfl
  have hInt8 : (34032007737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34032007737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226613035527581822551 : Int) * 34032007737500000000 = (2226613035527581822551 : Int) * 34032007737500000000 := rfl
  have hBridge11 : q11EdgeS000G015082P03AtanArgument = q11EdgeS000G015082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P03AtanMagnitude = q11EdgeS000G015082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P03AtanMagnitude = N3.frac (2226613035527581822551) (34032007737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34032007737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34032007737499999999 rfl
  have hInt5 : (1 : Int) * 34032007737500000000 < (2226613035527581822551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2192581027790081822550 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34032007737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34032007737500000000 * (2226613035527581822551 : Int) = (34032007737500000000 : Int) * 1 * (2226613035527581822551 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P03AtanMagnitude) = N3.frac (34032007737500000000) (2226613035527581822551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P03AtanReduced = N3.frac (34032007737500000000) (2226613035527581822551) := rfl
  have hInt14 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34032007737500000000 : Int) * 2226613035527581822551 = (34032007737500000000 : Int) * 2226613035527581822551 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P03AtanMagnitude) = q11EdgeS000G015082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P03AtanIndex_exact : atIdx q11EdgeS000G015082P03AtanReduced = q11EdgeS000G015082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P03AtanReduced = N3.frac (34032007737500000000) (2226613035527581822551) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226613035527581822551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226613035527581822550 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34032007737500000000 : Int) * 8 < (1 : Int) * 2226613035527581822551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1954356973627581822550 rfl
  have hBridge13 : q11EdgeS000G015082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P03AtanIndex]
theorem q11EdgeS000G015082P03AtanRatio_exact : (q11EdgeS000G015082P03AtanReduced - (q11EdgeS000G015082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P03AtanReduced * ((q11EdgeS000G015082P03AtanIndex : Rat) / 4)) = q11EdgeS000G015082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P03AtanReduced = N3.frac (34032007737500000000) (2226613035527581822551) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34032007737500000000 : Int) * 1 - (0 : Int) * 2226613035527581822551) * (2226613035527581822551 : Int) = (34032007737500000000 : Int) * 2226613035527581822551 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P03AtanReduced - ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (34032007737500000000) (2226613035527581822551) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34032007737500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226613035527581822551 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P03AtanReduced * ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P03AtanReduced * ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34032007737500000000 : Int) * 1 * (2226613035527581822551 : Int) = (34032007737500000000 : Int) * 2226613035527581822551 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P03AtanReduced - ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P03AtanReduced * ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34032007737500000000) (2226613035527581822551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P03AtanRatio = N3.frac (34032007737500000000) (2226613035527581822551) := rfl
  have hInt35 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226613035527581822551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34032007737500000000 : Int) * 2226613035527581822551 = (34032007737500000000 : Int) * 2226613035527581822551 := rfl
  have hBridge38 : ((q11EdgeS000G015082P03AtanReduced - ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P03AtanReduced * ((q11EdgeS000G015082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P03AtanDown_exact : rdn q11EdgeS000G015082P03AtanRatio = q11EdgeS000G015082P03AtanDown := by
  have hBridge1 : q11EdgeS000G015082P03AtanRatio = N3.frac (34032007737500000000) (2226613035527581822551) := rfl
  have hInt2 : 0 < (2226613035527581822551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16805159956 : Int) * 2226613035527581822551 ≤ (34032007737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1788328538952437032244 rfl
  have hInt4 : (34032007737500000000 : Int) * 1099511627776 < ((16805159956 : Int)+1) * 2226613035527581822551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438284496575144790306 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P03AtanRatio) = N3.frac (16805159956) 1099511627776 := root129_rdn_cert (16805159956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16805159956 : Int) * 274877906944 = (4201289989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P03AtanRatio) = q11EdgeS000G015082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P03AtanUp_exact : rup q11EdgeS000G015082P03AtanRatio = q11EdgeS000G015082P03AtanUp := by
  have hBridge1 : q11EdgeS000G015082P03AtanRatio = N3.frac (34032007737500000000) (2226613035527581822551) := rfl
  have hInt2 : 0 < (2226613035527581822551 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16805159957 : Int)-1) * 2226613035527581822551 < (34032007737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1788328538952437032243 rfl
  have hInt4 : (34032007737500000000 : Int) * 1099511627776 ≤ (16805159957 : Int) * 2226613035527581822551 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438284496575144790307 rfl
  have hBridge5 : (rup q11EdgeS000G015082P03AtanRatio) = N3.frac (16805159957) 1099511627776 := root129_rup_cert (16805159957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P03AtanUp = N3.frac (16805159957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16805159957 : Int) * 1099511627776 = (16805159957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P03AtanRatio) = q11EdgeS000G015082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P03AtanH0 : Rat := ((8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G015082P03AtanH1 : Rat := ((37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G015082P03AtanH2 : Rat := ((298882017314561357084391343760253340447723623582857178023167134198705133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G015082P03AtanH3 : Rat := ((565087414151688909552640656741602380657726375375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G015082P03AtanH4 : Rat := ((830977643446912513029407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G015082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P03AtanP1 : Rat := ((17650837571671620121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G015082P03AtanP2 : Rat := ((311552066981534495371823805768932054641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G015082P03AtanP3 : Rat := ((5499154929409622271065451548205770699024798361589767031561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G015082P03AtanP4 : Rat := ((97064690440466556730128255355407808461083441031225192867425562664429809638881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G015082P03AtanP5 : Rat := ((1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G015082P03AtanP6 : Rat := ((30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G015082P03AtanH6_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 6 0 = q11EdgeS000G015082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P03AtanH5_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 5 1 = q11EdgeS000G015082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17650837571671620121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH6)) = q11EdgeS000G015082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P03AtanDown ^ 2) 5 0 q11EdgeS000G015082P03AtanH6 q11EdgeS000G015082P03AtanH5 q11EdgeS000G015082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1dcb3eafa766a493 : q11EdgeS000G015082P03AtanH4 = N3.frac (830977643446912513029407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanH4_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 4 2 = q11EdgeS000G015082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH4 = N3.frac (830977643446912513029407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dcb3eafa766a493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17650837571671620121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-17650837571671620121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH5) = N3.frac (-17650837571671620121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-17650837571671620121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830977643446912513029407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH5)) = N3.frac (830977643446912513029407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830977643446912513029407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830977643446912513029407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH5)) = q11EdgeS000G015082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P03AtanDown ^ 2) 4 1 q11EdgeS000G015082P03AtanH5 q11EdgeS000G015082P03AtanH4 q11EdgeS000G015082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d0708e09a397a48 : q11EdgeS000G015082P03AtanH3 = N3.frac (565087414151688909552640656741602380657726375375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanH3_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 3 3 = q11EdgeS000G015082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH3 = N3.frac (565087414151688909552640656741602380657726375375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7d0708e09a397a48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P03AtanH4 = N3.frac (830977643446912513029407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1dcb3eafa766a493
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17650837571671620121 : Int) * (830977643446912513029407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-14667451410171906634369594342527621405898247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH4) = N3.frac (-14667451410171906634369594342527621405898247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-14667451410171906634369594342527621405898247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565087414151688909552640656741602380657726375375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH4)) = N3.frac (565087414151688909552640656741602380657726375375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565087414151688909552640656741602380657726375375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565087414151688909552640656741602380657726375375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH4)) = q11EdgeS000G015082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P03AtanDown ^ 2) 3 2 q11EdgeS000G015082P03AtanH4 q11EdgeS000G015082P03AtanH3 q11EdgeS000G015082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42564cf3f41e1e7e : q11EdgeS000G015082P03AtanH2 = N3.frac (298882017314561357084391343760253340447723623582857178023167134198705133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanH2_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 2 4 = q11EdgeS000G015082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH2 = N3.frac (298882017314561357084391343760253340447723623582857178023167134198705133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_42564cf3f41e1e7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P03AtanH3 = N3.frac (565087414151688909552640656741602380657726375375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7d0708e09a397a48
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17650837571671620121 : Int) * (565087414151688909552640656741602380657726375375 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-9974266160987391775303904924064892313006754854537929461939248920375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH3) = N3.frac (-9974266160987391775303904924064892313006754854537929461939248920375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-9974266160987391775303904924064892313006754854537929461939248920375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298882017314561357084391343760253340447723623582857178023167134198705133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH3)) = N3.frac (298882017314561357084391343760253340447723623582857178023167134198705133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298882017314561357084391343760253340447723623582857178023167134198705133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298882017314561357084391343760253340447723623582857178023167134198705133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH3)) = q11EdgeS000G015082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P03AtanDown ^ 2) 2 3 q11EdgeS000G015082P03AtanH3 q11EdgeS000G015082P03AtanH2 q11EdgeS000G015082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e72830a828219dc4 : q11EdgeS000G015082P03AtanH1 = N3.frac (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanH1_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 1 5 = q11EdgeS000G015082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH1 = N3.frac (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e72830a828219dc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P03AtanH2 = N3.frac (298882017314561357084391343760253340447723623582857178023167134198705133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_42564cf3f41e1e7e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17650837571671620121 : Int) * (298882017314561357084391343760253340447723623582857178023167134198705133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-5275517940712867303643451541817599199560548040062711443623630952156541592580709522468781093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH2) = N3.frac (-5275517940712867303643451541817599199560548040062711443623630952156541592580709522468781093) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-5275517940712867303643451541817599199560548040062711443623630952156541592580709522468781093 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH2)) = N3.frac (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH2)) = q11EdgeS000G015082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P03AtanDown ^ 2) 1 4 q11EdgeS000G015082P03AtanH2 q11EdgeS000G015082P03AtanH1 q11EdgeS000G015082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8b8080a960c0c22 : q11EdgeS000G015082P03AtanH0 = N3.frac (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanH0_exact : hsum (-q11EdgeS000G015082P03AtanDown ^ 2) 0 6 = q11EdgeS000G015082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge8 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (-17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P03AtanH0 = N3.frac (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b8b8080a960c0c22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P03AtanH1 = N3.frac (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e72830a828219dc4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17650837571671620121 : Int) * (37639149324720590006937232870263490817031575366906439200312251873116809878033881620746714727387 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-664362511066536679195540771536873567562605960183927422587441012385018170507669553819861596201207066912537138953827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH1) = N3.frac (-664362511066536679195540771536873567562605960183927422587441012385018170507669553819861596201207066912537138953827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-664362511066536679195540771536873567562605960183927422587441012385018170507669553819861596201207066912537138953827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH1)) = N3.frac (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P03AtanDown ^ 2)) * q11EdgeS000G015082P03AtanH1)) = q11EdgeS000G015082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P03AtanDown ^ 2) 0 5 q11EdgeS000G015082P03AtanH1 q11EdgeS000G015082P03AtanH0 q11EdgeS000G015082P03AtanH1_exact hBridge33
theorem q11EdgeS000G015082P03AtanP0_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62f1b3d257f2cf2c : q11EdgeS000G015082P03AtanP1 = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanP1_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP1 = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_62f1b3d257f2cf2c
  have hBridge2 : q11EdgeS000G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge10 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17650837571671620121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03AtanP0 * (q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17650837571671620121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (17650837571671620121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P03AtanP0 * (q11EdgeS000G015082P03AtanDown ^ 2)) = q11EdgeS000G015082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03AtanDown ^ 2) 0 q11EdgeS000G015082P03AtanP0 q11EdgeS000G015082P03AtanP1 q11EdgeS000G015082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad96c95703e3ea4f : q11EdgeS000G015082P03AtanP2 = N3.frac (311552066981534495371823805768932054641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanP2_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP2 = N3.frac (311552066981534495371823805768932054641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad96c95703e3ea4f
  have hBridge2 : q11EdgeS000G015082P03AtanP1 = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_62f1b3d257f2cf2c
  have hBridge3 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge10 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17650837571671620121 : Int) * (17650837571671620121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (311552066981534495371823805768932054641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03AtanP1 * (q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (311552066981534495371823805768932054641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311552066981534495371823805768932054641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (311552066981534495371823805768932054641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P03AtanP1 * (q11EdgeS000G015082P03AtanDown ^ 2)) = q11EdgeS000G015082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03AtanDown ^ 2) 1 q11EdgeS000G015082P03AtanP1 q11EdgeS000G015082P03AtanP2 q11EdgeS000G015082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f0bbcf59c379100 : q11EdgeS000G015082P03AtanP3 = N3.frac (5499154929409622271065451548205770699024798361589767031561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanP3_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP3 = N3.frac (5499154929409622271065451548205770699024798361589767031561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f0bbcf59c379100
  have hBridge2 : q11EdgeS000G015082P03AtanP2 = N3.frac (311552066981534495371823805768932054641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad96c95703e3ea4f
  have hBridge3 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge10 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311552066981534495371823805768932054641 : Int) * (17650837571671620121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5499154929409622271065451548205770699024798361589767031561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03AtanP2 * (q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (5499154929409622271065451548205770699024798361589767031561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5499154929409622271065451548205770699024798361589767031561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5499154929409622271065451548205770699024798361589767031561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P03AtanP2 * (q11EdgeS000G015082P03AtanDown ^ 2)) = q11EdgeS000G015082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03AtanDown ^ 2) 2 q11EdgeS000G015082P03AtanP2 q11EdgeS000G015082P03AtanP3 q11EdgeS000G015082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1d005734d5a69ac3 : q11EdgeS000G015082P03AtanP4 = N3.frac (97064690440466556730128255355407808461083441031225192867425562664429809638881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanP4_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP4 = N3.frac (97064690440466556730128255355407808461083441031225192867425562664429809638881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1d005734d5a69ac3
  have hBridge2 : q11EdgeS000G015082P03AtanP3 = N3.frac (5499154929409622271065451548205770699024798361589767031561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0f0bbcf59c379100
  have hBridge3 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge10 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5499154929409622271065451548205770699024798361589767031561 : Int) * (17650837571671620121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (97064690440466556730128255355407808461083441031225192867425562664429809638881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03AtanP3 * (q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (97064690440466556730128255355407808461083441031225192867425562664429809638881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97064690440466556730128255355407808461083441031225192867425562664429809638881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (97064690440466556730128255355407808461083441031225192867425562664429809638881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P03AtanP3 * (q11EdgeS000G015082P03AtanDown ^ 2)) = q11EdgeS000G015082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03AtanDown ^ 2) 3 q11EdgeS000G015082P03AtanP3 q11EdgeS000G015082P03AtanP4 q11EdgeS000G015082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_319b74b903a2fb3a : q11EdgeS000G015082P03AtanP5 = N3.frac (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanP5_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP5 = N3.frac (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_319b74b903a2fb3a
  have hBridge2 : q11EdgeS000G015082P03AtanP4 = N3.frac (97064690440466556730128255355407808461083441031225192867425562664429809638881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1d005734d5a69ac3
  have hBridge3 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge10 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97064690440466556730128255355407808461083441031225192867425562664429809638881 : Int) * (17650837571671620121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03AtanP4 * (q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P03AtanP4 * (q11EdgeS000G015082P03AtanDown ^ 2)) = q11EdgeS000G015082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03AtanDown ^ 2) 4 q11EdgeS000G015082P03AtanP4 q11EdgeS000G015082P03AtanP5 q11EdgeS000G015082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67cb65be79a5f8a1 : q11EdgeS000G015082P03AtanP6 = N3.frac (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanP6_exact : (q11EdgeS000G015082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P03AtanP6 = N3.frac (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_67cb65be79a5f8a1
  have hBridge2 : q11EdgeS000G015082P03AtanP5 = N3.frac (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_319b74b903a2fb3a
  have hBridge3 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201289989 : Int) * (4201289989 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (17650837571671620121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P03AtanDown ^ 2) = (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanDown) := pow_two q11EdgeS000G015082P03AtanDown
  have hBridge10 : (q11EdgeS000G015082P03AtanDown ^ 2) = N3.frac (17650837571671620121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1713273084909262237439604409403456206818981182642890302882564172335001242621516128343723223524601 : Int) * (17650837571671620121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P03AtanP5 * (q11EdgeS000G015082P03AtanDown ^ 2)) = N3.frac (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P03AtanP5 * (q11EdgeS000G015082P03AtanDown ^ 2)) = q11EdgeS000G015082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P03AtanDown ^ 2) 5 q11EdgeS000G015082P03AtanP5 q11EdgeS000G015082P03AtanP6 q11EdgeS000G015082P03AtanP5_exact hBridge19
def q11EdgeS000G015082P03AtanSeries : QI := ⟨((2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Rat) / (3465 * 2 ^ 494)), ((2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS000G015082P03AtanShifted : QI := ⟨((2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Rat) / (3465 * 2 ^ 494)), ((2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS000G015082P03AtanPositive : QI := ⟨((5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851 : Rat) / (66089630126953125 * 2 ^ 494)), ((5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS000G015082P03AtanValue : QI := ⟨((855152487319 : Rat) / 549755813888), ((106894060915 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_23911d0e1b7b7b6b : q11EdgeS000G015082P03AtanSeries.lo = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11c30211cdb73a97 : q11EdgeS000G015082P03AtanSeries.hi = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanSeries_exact : atser q11EdgeS000G015082P03AtanRatio = q11EdgeS000G015082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P03AtanRatio q11EdgeS000G015082P03AtanDown q11EdgeS000G015082P03AtanUp q11EdgeS000G015082P03AtanH0 q11EdgeS000G015082P03AtanP6 q11EdgeS000G015082P03AtanSeries
    q11EdgeS000G015082P03AtanDown_exact q11EdgeS000G015082P03AtanUp_exact q11EdgeS000G015082P03AtanH0_exact q11EdgeS000G015082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03AtanDown = N3.frac (4201289989) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G015082P03AtanUp = N3.frac (16805159957) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P03AtanH0 = N3.frac (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b8b8080a960c0c22
  have hBridge7 : q11EdgeS000G015082P03AtanP6 = N3.frac (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_67cb65be79a5f8a1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4201289989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4201289989 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4201289989 : Int) * (8532332604395612867729984080915814491095018429799989366604964849344579102969357003480582174227313336395272837011866013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (35846803553665585736713563274280977373218630576889194598223889739248273396723759752490008044473065330563649117061581354626243857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanH0) = N3.frac (35846803553665585736713563274280977373218630576889194598223889739248273396723759752490008044473065330563649117061581354626243857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4201289989 : Int) * (30240704937650147703083294330805708356209302249977106401134474378880873129809441798256460895134921294558273570096721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (127049970914852434729335188905154476820995787531503992602274085450769205303847505304693026813300323639130594927170643699026069 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) = N3.frac (127049970914852434729335188905154476820995787531503992602274085450769205303847505304693026813300323639130594927170643699026069) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127049970914852434729335188905154476820995787531503992602274085450769205303847505304693026813300323639130594927170643699026069 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9773074685757879594564245300396498216999675963961845584790314265443785023372885023437925139484640279933122686705434130694313 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) / (13 : Rat)) = N3.frac (9773074685757879594564245300396498216999675963961845584790314265443785023372885023437925139484640279933122686705434130694313) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((35846803553665585736713563274280977373218630576889194598223889739248273396723759752490008044473065330563649117061581354626243857 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (9773074685757879594564245300396498216999675963961845584790314265443785023372885023437925139484640279933122686705434130694313 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanH0) - ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) / (13 : Rat))) = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((35846803553665585736713563274280977373218630576889194598223889739248273396723759752490008044473065330563649117061581354626243857 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (9773074685757879594564245300396498216999675963961845584790314265443785023372885023437925139484640279933122686705434130694313 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2708507897917485623307225040557801135435063381473522884010245696382423281705374948113686496560941285971255248076763508447205332503562715468952012042097 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanH0) + ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) / (13 : Rat))) = N3.frac (2708507897917485623307225040557801135435063381473522884010245696382423281705374948113686496560941285971255248076763508447205332503562715468952012042097) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16805159957 : Int) * 274877906944 - (4201289989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G015082P03AtanUp - q11EdgeS000G015082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((2708507897917485623307225040557801135435063381473522884010245696382423281705374948113686496560941285971255248076763508447205332503562715468952012042097 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanH0) + ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P03AtanUp - q11EdgeS000G015082P03AtanDown)) = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P03AtanSeries.lo = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23911d0e1b7b7b6b
  have hBridge52 : q11EdgeS000G015082P03AtanSeries.hi = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11c30211cdb73a97
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanH0) - ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) / (13 : Rat))) = q11EdgeS000G015082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanH0) + ((q11EdgeS000G015082P03AtanDown * q11EdgeS000G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P03AtanUp - q11EdgeS000G015082P03AtanDown)) = q11EdgeS000G015082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ee23f24a936072f0 : q11EdgeS000G015082P03AtanShifted.lo = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4693a11907c90721 : q11EdgeS000G015082P03AtanShifted.hi = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanShifted_exact : atanS q11EdgeS000G015082P03AtanReduced = q11EdgeS000G015082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P03AtanReduced q11EdgeS000G015082P03AtanRatio q11EdgeS000G015082P03AtanIndex q11EdgeS000G015082P03AtanSeries q11EdgeS000G015082P03AtanShifted
    q11EdgeS000G015082P03AtanIndex_exact q11EdgeS000G015082P03AtanRatio_exact q11EdgeS000G015082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03AtanSeries.lo = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23911d0e1b7b7b6b
  have hBridge5 : q11EdgeS000G015082P03AtanSeries.hi = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11c30211cdb73a97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P03AtanSeries.lo) = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P03AtanSeries.hi) = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P03AtanShifted.lo = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ee23f24a936072f0
  have hBridge17 : q11EdgeS000G015082P03AtanShifted.hi = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4693a11907c90721
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P03AtanSeries.lo) = q11EdgeS000G015082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P03AtanSeries.hi) = q11EdgeS000G015082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26f5f1c70b0ae89e : q11EdgeS000G015082P03AtanPositive.lo = N3.frac (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_291068d7989ab082 : q11EdgeS000G015082P03AtanPositive.hi = N3.frac (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P03AtanPositive_exact : atanP q11EdgeS000G015082P03AtanMagnitude = q11EdgeS000G015082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P03AtanMagnitude q11EdgeS000G015082P03AtanReduced q11EdgeS000G015082P03AtanShifted q11EdgeS000G015082P03AtanPositive
    q11EdgeS000G015082P03AtanReduced_exact q11EdgeS000G015082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03AtanMagnitude = N3.frac (2226613035527581822551) (34032007737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34032007737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34032007737499999999 rfl
  have hInt7 : (1 : Int) * 34032007737500000000 < (2226613035527581822551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2192581027790081822550 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P03AtanShifted.lo = N3.frac (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ee23f24a936072f0
  have hBridge24 : q11EdgeS000G015082P03AtanShifted.hi = N3.frac (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4693a11907c90721
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (2708507898078669378807018824606019183072307267011786392156265349430446548275673516645713620037757413377539456375518205238610920122103348726113598156657 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P03AtanShifted.hi) = N3.frac (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (2708507897917485623307157313150228833329473051253591136277601888627993026115472351235826971130729311878042823255546879890065395963343846810426300453007 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P03AtanShifted.lo) = N3.frac (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P03AtanPositive.lo = N3.frac (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26f5f1c70b0ae89e
  have hBridge46 : q11EdgeS000G015082P03AtanPositive.hi = N3.frac (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_291068d7989ab082
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P03AtanShifted.hi) = q11EdgeS000G015082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P03AtanShifted.lo) = q11EdgeS000G015082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P03AtanValue_exact : atanI q11EdgeS000G015082P03AtanArgument = q11EdgeS000G015082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P03AtanArgument q11EdgeS000G015082P03AtanMagnitude q11EdgeS000G015082P03AtanPositive q11EdgeS000G015082P03AtanValue
    q11EdgeS000G015082P03AtanMagnitude_exact q11EdgeS000G015082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03AtanArgument = N3.frac (2226613035527581822551) (34032007737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34032007737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34032007737499999999 rfl
  have hInt7 : (0 : Int) * 34032007737500000000 ≤ (2226613035527581822551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226613035527581822551 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P03AtanPositive.lo = N3.frac (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26f5f1c70b0ae89e
  have hBridge10 : q11EdgeS000G015082P03AtanPositive.hi = N3.frac (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_291068d7989ab082
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1710304974638 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2756516678154758693938389164263948380520963305087577909840743073366504378348681403408016062755555238457229524701630584464637518898376910575769944942414229099696357376 rfl
  have hInt13 : (5258052422757412754035047536093037325808134640481963966915328009678768194952415873459596490519034389049655094336411123031464170241716526286668759266225439251268120851 : Int) * 1099511627776 < ((1710304974638 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 623751673984276644104496586121464509922440621266836164448937821977843457592096057128502889467882161564270574153267524389339742266852435857447386257585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P03AtanPositive.lo) = N3.frac (1710304974638) 1099511627776 := root129_rdn_cert (1710304974638 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1710304974640 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2756516696739400831521279429326976750048169083984073204379989488600114647823014943840151191538239247103198625598646061863037993831324923257960607688171266622128914431 rfl
  have hInt17 : (5258052422760487090208791329167815417799535329757843425011470952864053859420242626580763394358372448820513512940911552168499190041387278082687441991264880966344363757 : Int) * 1099511627776 ≤ (1710304974640 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 623751655399634506521606321058436140395234842370340869909691406744233188117762516696367760685198152918301473256252046990939267333904423175256723511828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS000G015082P03AtanPositive.hi) = N3.frac (1710304974640) 1099511627776 := root129_rup_cert (1710304974640 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P03AtanValue.lo = N3.frac (855152487319) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G015082P03AtanValue.hi = N3.frac (106894060915) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710304974638 : Int) * 549755813888 = (855152487319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P03AtanPositive.lo) = q11EdgeS000G015082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710304974640 : Int) * 68719476736 = (106894060915 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P03AtanPositive.hi) = q11EdgeS000G015082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P03 : EV := ⟨⟨((-781177913845 : Rat) / 1099511627776), ((-781177913839 : Rat) / 1099511627776)⟩, ⟨((634762922639 : Rat) / 1099511627776), ((1269525845283 : Rat) / 2199023255552)⟩, ⟨((855152487319 : Rat) / 549755813888), ((106894060915 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G015082P03AtU_exact : edge q11EdgeS000G015082P03U q11EdgeS000G015082Y = q11EdgeS000G015082P03 := by
  refine q11Edge082_exact q11EdgeS000G015082P03U q11EdgeS000G015082Y q11EdgeS000G015082P03LogArgument q11EdgeS000G015082P03AtanArgument q11EdgeS000G015082P03LogValue q11EdgeS000G015082P03AtanValue q11EdgeS000G015082P03
    q11EdgeS000G015082P03LogArgument_exact q11EdgeS000G015082P03AtanArgument_exact q11EdgeS000G015082P03LogValue_exact q11EdgeS000G015082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P03U = N3.frac (2226613035527581822551) (1250176682755957401250) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (1250176682755957401250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250176682755957401249 rfl
  have hInt18 : (0 : Int) * 1250176682755957401250 ≤ (2226613035527581822551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226613035527581822551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P03LogValue.lo = N3.frac (634762922639) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G015082P03LogValue.hi = N3.frac (1269525845283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634762922639 : Int) * (1099511627776 : Int) = (634762922639 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) = N3.frac (634762922639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269525845283 : Int) * (2199023255552 : Int) = (1269525845283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) = N3.frac (1269525845283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P03AtanValue.lo = N3.frac (855152487319) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G015082P03AtanValue.hi = N3.frac (106894060915) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634762922639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464748705137 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464748705137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374583799464602672009702277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226613035527581822551 : Int) * (-464748705137 : Int) * (1374583799464602672009702277120000 : Int) = (-1034815525102608629679395756144487 : Int) * 1250176682755957401250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1034815525102608629679395756144487) (1374583799464602672009702277120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (330428797948221796156178432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (855152487319 : Int) * (330428797948221796156178432 : Int) = (13991613492876239726328125 : Int) * 1000141346204765921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.lo) = N3.frac (13991613492876239726328125) (330428797948221796156178432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374583799464602672009702277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (330428797948221796156178432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374583799464602672009702277120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1034815525102608629679395756144487 : Int) * 330428797948221796156178432 + (13991613492876239726328125 : Int) * 1374583799464602672009702277120000) * (1374583799464602672009702277120000 : Int) = (-976610412972243472417870756144487 : Int) * 1374583799464602672009702277120000 * 330428797948221796156178432 := rfl
  have hBridge57 : ((q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.lo)) = N3.frac (-976610412972243472417870756144487) (1374583799464602672009702277120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269525845283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929497410269 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929497410269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250176682755957401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226613035527581822551 : Int) * (-929497410269 : Int) * (2749167598929205344019404554240000 : Int) = (-2069631050194084194181153603176219 : Int) * 1250176682755957401250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2069631050194084194181153603176219) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536946796665860418753789952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (106894060915 : Int) * (536946796665860418753789952 : Int) = (22736371925950477061328125 : Int) * 1000141346204765921 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.hi) = N3.frac (22736371925950477061328125) (536946796665860418753789952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536946796665860418753789952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2069631050194084194181153603176219 : Int) * 536946796665860418753789952 + (22736371925950477061328125 : Int) * 2749167598929205344019404554240000) * (2749167598929205344019404554240000 : Int) = (-1953220825933217751627153603176219 : Int) * 2749167598929205344019404554240000 * 536946796665860418753789952 := rfl
  have hBridge77 : ((q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.hi)) = N3.frac (-1953220825933217751627153603176219) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374583799464602672009702277120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-781177913845 : Int) * 1374583799464602672009702277120000 ≤ (-976610412972243472417870756144487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 789136577588364879734819507929088 rfl
  have hInt80 : (-976610412972243472417870756144487 : Int) * 1099511627776 < ((-781177913845 : Int)+1) * 1374583799464602672009702277120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585447221876237792274882769190911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.lo))) = N3.frac (-781177913845) 1099511627776 := root129_rdn_cert (-781177913845 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749167598929205344019404554240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-781177913839 : Int)-1) * 2749167598929205344019404554240000 < (-1953220825933217751627153603176219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223044129027439290330210218541055 rfl
  have hInt84 : (-1953220825933217751627153603176219 : Int) * 1099511627776 ≤ (-781177913839 : Int) * 2749167598929205344019404554240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2526123469901766053689194335698944 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.hi))) = N3.frac (-781177913839) 1099511627776 := root129_rup_cert (-781177913839 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P03.g.lo = N3.frac (-781177913845) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-781177913845 : Int) * 1099511627776 = (-781177913845 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.lo))) = q11EdgeS000G015082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P03.g.hi = N3.frac (-781177913839) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-781177913839 : Int) * 1099511627776 = (-781177913839 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P03AtanValue.hi))) = q11EdgeS000G015082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P03.l.lo = N3.frac (634762922639) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634762922639 : Int) * 1099511627776 = (634762922639 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.lo) = q11EdgeS000G015082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P03.l.hi = N3.frac (1269525845283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269525845283 : Int) * 2199023255552 = (1269525845283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P03LogValue.hi) = q11EdgeS000G015082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P03.a.lo = N3.frac (855152487319) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855152487319 : Int) * 549755813888 = (855152487319 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G015082P03AtanValue.lo = q11EdgeS000G015082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P03.a.hi = N3.frac (106894060915) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106894060915 : Int) * 68719476736 = (106894060915 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G015082P03AtanValue.hi = q11EdgeS000G015082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P03_exact : edge (q11EdgeS000G015082X - pinnedEdge 3) q11EdgeS000G015082Y = q11EdgeS000G015082P03 := by
  rw [q11EdgeS000G015082P03U_exact]
  exact q11EdgeS000G015082P03AtU_exact

end Li2Lean.P0.Q11Data
end
