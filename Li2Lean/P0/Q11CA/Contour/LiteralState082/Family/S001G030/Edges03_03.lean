/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P03U : Rat := ((88956449519836285359 : Rat) / 50146478947579611250)
def q11EdgeS001G030082P03LogArgument : Rat := ((7951657423625293251810673957843677758881 : Rat) / 2514669350840045155500474656701126562500)
def q11EdgeS001G030082P03AtanArgument : Rat := ((88956449519836285359 : Rat) / 6197379482500000000)
theorem q11EdgeS001G030082P03U_exact : q11EdgeS001G030082X - pinnedEdge 3 = q11EdgeS001G030082P03U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (20 : Int) * 200585915790318445000) * (50146478947579611250 : Int) = (88956449519836285359 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 3) = N3.frac (88956449519836285359) (50146478947579611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P03U = N3.frac (88956449519836285359) (50146478947579611250) := rfl
  have hInt9 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88956449519836285359 : Int) * 50146478947579611250 = (88956449519836285359 : Int) * 50146478947579611250 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 3) = q11EdgeS001G030082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P03LogArgument_exact : q11EdgeS001G030082P03U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P03LogArgument := by
  have hBridge1 : q11EdgeS001G030082P03U = N3.frac (88956449519836285359) (50146478947579611250) := rfl
  have hInt2 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88956449519836285359 : Int) * (88956449519836285359 : Int) * (2514669350840045155500474656701126562500 : Int) = (7913249911175181284004423957843677758881 : Int) * 50146478947579611250 * 50146478947579611250 := rfl
  have hBridge6 : (q11EdgeS001G030082P03U * q11EdgeS001G030082P03U) = N3.frac (7913249911175181284004423957843677758881) (2514669350840045155500474656701126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03U ^ 2) = (q11EdgeS001G030082P03U * q11EdgeS001G030082P03U) := pow_two q11EdgeS001G030082P03U
  have hBridge8 : (q11EdgeS001G030082P03U ^ 2) = N3.frac (7913249911175181284004423957843677758881) (2514669350840045155500474656701126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7913249911175181284004423957843677758881 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 2514669350840045155500474656701126562500) * (2514669350840045155500474656701126562500 : Int) = (7951657423625293251810673957843677758881 : Int) * 2514669350840045155500474656701126562500 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P03U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (7951657423625293251810673957843677758881) (2514669350840045155500474656701126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P03LogArgument = N3.frac (7951657423625293251810673957843677758881) (2514669350840045155500474656701126562500) := rfl
  have hInt23 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7951657423625293251810673957843677758881 : Int) * 2514669350840045155500474656701126562500 = (7951657423625293251810673957843677758881 : Int) * 2514669350840045155500474656701126562500 := rfl
  have hBridge26 : ((q11EdgeS001G030082P03U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P03AtanArgument_exact : q11EdgeS001G030082P03U / q11EdgeS001G030082Y = q11EdgeS001G030082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P03U = N3.frac (88956449519836285359) (50146478947579611250) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6197379482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88956449519836285359 : Int) * 40117183158063689 * (6197379482500000000 : Int) = (88956449519836285359 : Int) * 50146478947579611250 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P03U / q11EdgeS001G030082Y) = N3.frac (88956449519836285359) (6197379482500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P03AtanArgument = N3.frac (88956449519836285359) (6197379482500000000) := rfl
  have hInt10 : (6197379482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6197379482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88956449519836285359 : Int) * 6197379482500000000 = (88956449519836285359 : Int) * 6197379482500000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P03U / q11EdgeS001G030082Y) = q11EdgeS001G030082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P03LogK : Int := 2
def q11EdgeS001G030082P03LogDown : Rat := ((869193776355 : Rat) / 1099511627776)
def q11EdgeS001G030082P03LogUp : Rat := ((217298444089 : Rat) / 274877906944)
def q11EdgeS001G030082P03LogY : Rat := ((-230317851421 : Rat) / 1968705404131)
theorem q11EdgeS001G030082P03LogK_exact : logRed q11EdgeS001G030082P03LogArgument = q11EdgeS001G030082P03LogK := by
  have hBridge1 : q11EdgeS001G030082P03LogArgument = N3.frac (7951657423625293251810673957843677758881) (2514669350840045155500474656701126562500) := rfl
  have hInt2 : (2514669350840045155500474656701126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1062354174037288767360005762375919958521 : Int) * 7951657423625293251810673957843677758881 + (-3359279203717569381745831765687374815366 : Int) * 2514669350840045155500474656701126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P03LogArgument.num = (7951657423625293251810673957843677758881 : Int) ∧ q11EdgeS001G030082P03LogArgument.den = (2514669350840045155500474656701126562500 : Nat) := N3.canonical hInt2 (1062354174037288767360005762375919958521) (-3359279203717569381745831765687374815366) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7951657423625293251810673957843677758881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7951657423625293251810673957843677758881 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7951657423625293251810673957843677758881 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2514669350840045155500474656701126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2514669350840045155500474656701126562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2514669350840045155500474656701126562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7951657423625293251810673957843677758881 : Int) * 1 * (10058677403360180622001898626804506250000 : Int) = (7951657423625293251810673957843677758881 : Int) * 2514669350840045155500474656701126562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P03LogArgument / pow2z (2 : Int)) = N3.frac (7951657423625293251810673957843677758881) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10058677403360180622001898626804506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058677403360180622001898626804506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7951657423625293251810673957843677758881 : Int) * 3 ≤ (4 : Int) * 10058677403360180622001898626804506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16379737342564842732575572633686991723357 rfl
  have hBridge42 : (q11EdgeS001G030082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10058677403360180622001898626804506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10058677403360180622001898626804506249999 rfl
  have hInt45 : (2 : Int) * 10058677403360180622001898626804506250000 ≤ (7951657423625293251810673957843677758881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3737617464155518511428224619922020776643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7951657423625293251810673957843677758881 : Int) - (Nat.log2 2514669350840045155500474656701126562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G030082P03LogDown_exact : rdn (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK) = q11EdgeS001G030082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogArgument = N3.frac (7951657423625293251810673957843677758881) (2514669350840045155500474656701126562500) := rfl
  have hInt10 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7951657423625293251810673957843677758881 : Int) * 1 * (10058677403360180622001898626804506250000 : Int) = (7951657423625293251810673957843677758881 : Int) * 2514669350840045155500474656701126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK) = N3.frac (7951657423625293251810673957843677758881) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10058677403360180622001898626804506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869193776355 : Int) * 10058677403360180622001898626804506250000 ≤ (7951657423625293251810673957843677758881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4019621310979315348216921848956231528656 rfl
  have hInt18 : (7951657423625293251810673957843677758881 : Int) * 1099511627776 < ((869193776355 : Int)+1) * 10058677403360180622001898626804506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6039056092380865273784976777848274721343 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK)) = N3.frac (869193776355) 1099511627776 := root129_rdn_cert (869193776355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P03LogDown = N3.frac (869193776355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869193776355 : Int) * 1099511627776 = (869193776355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK)) = q11EdgeS001G030082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P03LogUp_exact : rup (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK) = q11EdgeS001G030082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogArgument = N3.frac (7951657423625293251810673957843677758881) (2514669350840045155500474656701126562500) := rfl
  have hInt10 : (2514669350840045155500474656701126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10058677403360180622001898626804506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7951657423625293251810673957843677758881 : Int) * 1 * (10058677403360180622001898626804506250000 : Int) = (7951657423625293251810673957843677758881 : Int) * 2514669350840045155500474656701126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK) = N3.frac (7951657423625293251810673957843677758881) (10058677403360180622001898626804506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10058677403360180622001898626804506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869193776356 : Int)-1) * 10058677403360180622001898626804506250000 < (7951657423625293251810673957843677758881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4019621310979315348216921848956231528655 rfl
  have hInt18 : (7951657423625293251810673957843677758881 : Int) * 1099511627776 ≤ (869193776356 : Int) * 10058677403360180622001898626804506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6039056092380865273784976777848274721344 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK)) = N3.frac (869193776356) 1099511627776 := root129_rup_cert (869193776356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P03LogUp = N3.frac (217298444089) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869193776356 : Int) * 274877906944 = (217298444089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P03LogArgument / pow2z q11EdgeS001G030082P03LogK)) = q11EdgeS001G030082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P03LogY_exact : logCoordinate q11EdgeS001G030082P03LogDown = q11EdgeS001G030082P03LogY := by
  have hBridge1 : q11EdgeS001G030082P03LogDown = N3.frac (869193776355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((869193776355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230317851421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P03LogDown - (1 : Rat)) = N3.frac (-230317851421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((869193776355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1968705404131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P03LogDown + (1 : Rat)) = N3.frac (1968705404131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-230317851421 : Int) * 1099511627776 * (1968705404131 : Int) = (-230317851421 : Int) * 1099511627776 * (1968705404131 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P03LogDown - (1 : Rat)) / (q11EdgeS001G030082P03LogDown + (1 : Rat))) = N3.frac (-230317851421) (1968705404131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P03LogDown = ((q11EdgeS001G030082P03LogDown - (1 : Rat)) / (q11EdgeS001G030082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P03LogDown = N3.frac (-230317851421) (1968705404131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt23 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-230317851421 : Int) * 1968705404131 = (-230317851421 : Int) * 1968705404131 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P03LogDown = q11EdgeS001G030082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P03LogH0 : Rat := ((434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084 : Rat) / 432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495)
def q11EdgeS001G030082P03LogH1 : Rat := ((37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629 : Rat) / 111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295)
def q11EdgeS001G030082P03LogH2 : Rat := ((5820897346116537410062137030884650488659071085710995068218441944516896799904 : Rat) / 28819709547937313725951491885772233038601692396937580032732646815610598299095)
def q11EdgeS001G030082P03LogH3 : Rat := ((1503169722972640839128069799790654286068592733084959 : Rat) / 10410130369847665008356258161734428499088404490253253)
def q11EdgeS001G030082P03LogH4 : Rat := ((43111227464949316835989940 : Rat) / 383704295857205799154650939)
def q11EdgeS001G030082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P03LogP1 : Rat := ((53046312683185831719241 : Rat) / 3875800968254604031865161)
def q11EdgeS001G030082P03LogP2 : Rat := ((2813911289282322033459589640295082065849616081 : Rat) / 15021833145523326130384210911593691917876485555921)
def q11EdgeS001G030082P03LogP3 : Rat := ((149267618114016635223876773104466830322158718559085075452692030714521 : Rat) / 58221635450378411567578771486408551593134732115025414207540700637597168281)
def q11EdgeS001G030082P03LogP4 : Rat := ((7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561 : Rat) / 225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241)
def q11EdgeS001G030082P03LogP5 : Rat := ((420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201 : Rat) / 874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801)
def q11EdgeS001G030082P03LogP6 : Rat := ((22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441 : Rat) / 3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961)
theorem q11EdgeS001G030082P03LogH6_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 6 0 = q11EdgeS001G030082P03LogH6 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P03LogH5_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 5 1 = q11EdgeS001G030082P03LogH5 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53046312683185831719241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3875800968254604031865161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH6)) = q11EdgeS001G030082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 5 0 q11EdgeS001G030082P03LogH6 q11EdgeS001G030082P03LogH5 q11EdgeS001G030082P03LogH6_exact hBridge32
theorem q11EdgeS001G030082P03LogH4_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 4 2 = q11EdgeS001G030082P03LogH4 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH4 = N3.frac (43111227464949316835989940) (383704295857205799154650939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42633810650800644350516771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53046312683185831719241 : Int) * (1 : Int) * (42633810650800644350516771 : Int) = (53046312683185831719241 : Int) * 3875800968254604031865161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH5) = N3.frac (53046312683185831719241) (42633810650800644350516771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42633810650800644350516771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383704295857205799154650939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42633810650800644350516771 + (53046312683185831719241 : Int) * 9) * (383704295857205799154650939 : Int) = (43111227464949316835989940 : Int) * 9 * 42633810650800644350516771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH5)) = N3.frac (43111227464949316835989940) (383704295857205799154650939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383704295857205799154650939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383704295857205799154650939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43111227464949316835989940 : Int) * 383704295857205799154650939 = (43111227464949316835989940 : Int) * 383704295857205799154650939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH5)) = q11EdgeS001G030082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 4 1 q11EdgeS001G030082P03LogH5 q11EdgeS001G030082P03LogH4 q11EdgeS001G030082P03LogH5_exact hBridge32
theorem q11EdgeS001G030082P03LogH3_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 3 3 = q11EdgeS001G030082P03LogH3 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH3 = N3.frac (1503169722972640839128069799790654286068592733084959) (10410130369847665008356258161734428499088404490253253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P03LogH4 = N3.frac (43111227464949316835989940) (383704295857205799154650939) := rfl
  have hInt19 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383704295857205799154650939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1487161481406809286908036880247775499869772070036179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53046312683185831719241 : Int) * (43111227464949316835989940 : Int) * (1487161481406809286908036880247775499869772070036179 : Int) = (2286891652261650317147559934696969456974380435540 : Int) * 3875800968254604031865161 * 383704295857205799154650939 := rfl
  have hBridge23 : ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH4) = N3.frac (2286891652261650317147559934696969456974380435540) (1487161481406809286908036880247775499869772070036179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1487161481406809286908036880247775499869772070036179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10410130369847665008356258161734428499088404490253253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1487161481406809286908036880247775499869772070036179 + (2286891652261650317147559934696969456974380435540 : Int) * 7) * (10410130369847665008356258161734428499088404490253253 : Int) = (1503169722972640839128069799790654286068592733084959 : Int) * 7 * 1487161481406809286908036880247775499869772070036179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH4)) = N3.frac (1503169722972640839128069799790654286068592733084959) (10410130369847665008356258161734428499088404490253253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10410130369847665008356258161734428499088404490253253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10410130369847665008356258161734428499088404490253253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1503169722972640839128069799790654286068592733084959 : Int) * 10410130369847665008356258161734428499088404490253253 = (1503169722972640839128069799790654286068592733084959 : Int) * 10410130369847665008356258161734428499088404490253253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH4)) = q11EdgeS001G030082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 3 2 q11EdgeS001G030082P03LogH4 q11EdgeS001G030082P03LogH3 q11EdgeS001G030082P03LogH4_exact hBridge32
theorem q11EdgeS001G030082P03LogH2_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 2 4 = q11EdgeS001G030082P03LogH2 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH2 = N3.frac (5820897346116537410062137030884650488659071085710995068218441944516896799904) (28819709547937313725951491885772233038601692396937580032732646815610598299095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P03LogH3 = N3.frac (1503169722972640839128069799790654286068592733084959) (10410130369847665008356258161734428499088404490253253) := rfl
  have hInt19 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10410130369847665008356258161734428499088404490253253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5763941909587462745190298377154446607720338479387516006546529363122119659819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53046312683185831719241 : Int) * (1503169722972640839128069799790654286068592733084959 : Int) * (5763941909587462745190298377154446607720338479387516006546529363122119659819 : Int) = (11391087305814932974367730746040776187746521264695812334382516278955428017 : Int) * 3875800968254604031865161 * 10410130369847665008356258161734428499088404490253253 := rfl
  have hBridge23 : ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH3) = N3.frac (11391087305814932974367730746040776187746521264695812334382516278955428017) (5763941909587462745190298377154446607720338479387516006546529363122119659819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5763941909587462745190298377154446607720338479387516006546529363122119659819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28819709547937313725951491885772233038601692396937580032732646815610598299095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5763941909587462745190298377154446607720338479387516006546529363122119659819 + (11391087305814932974367730746040776187746521264695812334382516278955428017 : Int) * 5) * (28819709547937313725951491885772233038601692396937580032732646815610598299095 : Int) = (5820897346116537410062137030884650488659071085710995068218441944516896799904 : Int) * 5 * 5763941909587462745190298377154446607720338479387516006546529363122119659819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH3)) = N3.frac (5820897346116537410062137030884650488659071085710995068218441944516896799904) (28819709547937313725951491885772233038601692396937580032732646815610598299095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28819709547937313725951491885772233038601692396937580032732646815610598299095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28819709547937313725951491885772233038601692396937580032732646815610598299095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5820897346116537410062137030884650488659071085710995068218441944516896799904 : Int) * 28819709547937313725951491885772233038601692396937580032732646815610598299095 = (5820897346116537410062137030884650488659071085710995068218441944516896799904 : Int) * 28819709547937313725951491885772233038601692396937580032732646815610598299095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH3)) = q11EdgeS001G030082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 2 3 q11EdgeS001G030082P03LogH3 q11EdgeS001G030082P03LogH2 q11EdgeS001G030082P03LogH3_exact hBridge32
theorem q11EdgeS001G030082P03LogH1_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 1 5 = q11EdgeS001G030082P03LogH1 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH1 = N3.frac (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629) (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P03LogH2 = N3.frac (5820897346116537410062137030884650488659071085710995068218441944516896799904) (28819709547937313725951491885772233038601692396937580032732646815610598299095) := rfl
  have hInt19 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28819709547937313725951491885772233038601692396937580032732646815610598299095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53046312683185831719241 : Int) * (5820897346116537410062137030884650488659071085710995068218441944516896799904 : Int) * (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) = (308777140718824426572777321781154138263665655912414643712354093818309750170041590447932331483752864 : Int) * 3875800968254604031865161 * 28819709547937313725951491885772233038601692396937580032732646815610598299095 := rfl
  have hBridge23 : ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH2) = N3.frac (308777140718824426572777321781154138263665655912414643712354093818309750170041590447932331483752864) (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 + (308777140718824426572777321781154138263665655912414643712354093818309750170041590447932331483752864 : Int) * 3) * (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) = (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629 : Int) * 3 * 111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH2)) = N3.frac (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629) (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629 : Int) * 111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 = (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629 : Int) * 111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH2)) = q11EdgeS001G030082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 1 4 q11EdgeS001G030082P03LogH2 q11EdgeS001G030082P03LogH1 q11EdgeS001G030082P03LogH2_exact hBridge32
theorem q11EdgeS001G030082P03LogH0_exact : hsum (q11EdgeS001G030082P03LogY ^ 2) 0 6 = q11EdgeS001G030082P03LogH0 := by
  have hBridge1 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt2 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge6 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge8 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P03LogH0 = N3.frac (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084) (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P03LogH1 = N3.frac (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629) (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295) := rfl
  have hInt19 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53046312683185831719241 : Int) * (37541929864289456823389509159801834026121446159037372417723921740715453717484820266738536160479862629 : Int) * (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) = (1991460950311330763644053762365101213054676114908384884796097974652970439225084610369165422627004962725350043558906576144589 : Int) * 3875800968254604031865161 * 111699458170711897190450195514062039663573341509374873322034702940691431901944336028871811486988329295 := rfl
  have hBridge23 : ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH1) = N3.frac (1991460950311330763644053762365101213054676114908384884796097974652970439225084610369165422627004962725350043558906576144589) (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 + (1991460950311330763644053762365101213054676114908384884796097974652970439225084610369165422627004962725350043558906576144589 : Int) * 1) * (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) = (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084 : Int) * 1 * 432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH1)) = N3.frac (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084) (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084 : Int) * 432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 = (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084 : Int) * 432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P03LogY ^ 2) * q11EdgeS001G030082P03LogH1)) = q11EdgeS001G030082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 0 5 q11EdgeS001G030082P03LogH1 q11EdgeS001G030082P03LogH0 q11EdgeS001G030082P03LogH1_exact hBridge32
theorem q11EdgeS001G030082P03LogP0_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P03LogP0 := by
  have hBridge1 : q11EdgeS001G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P03LogP1_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P03LogP1 := by
  have hBridge1 : q11EdgeS001G030082P03LogP1 = N3.frac (53046312683185831719241) (3875800968254604031865161) := rfl
  have hBridge2 : q11EdgeS001G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt4 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge8 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge10 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53046312683185831719241 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1 * 3875800968254604031865161 := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogP0 * (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53046312683185831719241 : Int) * 3875800968254604031865161 = (53046312683185831719241 : Int) * 3875800968254604031865161 := rfl
  have hBridge19 : (q11EdgeS001G030082P03LogP0 * (q11EdgeS001G030082P03LogY ^ 2)) = q11EdgeS001G030082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 0 q11EdgeS001G030082P03LogP0 q11EdgeS001G030082P03LogP1 q11EdgeS001G030082P03LogP0_exact hBridge19
theorem q11EdgeS001G030082P03LogP2_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P03LogP2 := by
  have hBridge1 : q11EdgeS001G030082P03LogP2 = N3.frac (2813911289282322033459589640295082065849616081) (15021833145523326130384210911593691917876485555921) := rfl
  have hBridge2 : q11EdgeS001G030082P03LogP1 = N3.frac (53046312683185831719241) (3875800968254604031865161) := rfl
  have hBridge3 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt4 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge8 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge10 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge9.trans hBridge8
  have hInt11 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15021833145523326130384210911593691917876485555921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53046312683185831719241 : Int) * (53046312683185831719241 : Int) * (15021833145523326130384210911593691917876485555921 : Int) = (2813911289282322033459589640295082065849616081 : Int) * 3875800968254604031865161 * 3875800968254604031865161 := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogP1 * (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (2813911289282322033459589640295082065849616081) (15021833145523326130384210911593691917876485555921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15021833145523326130384210911593691917876485555921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15021833145523326130384210911593691917876485555921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2813911289282322033459589640295082065849616081 : Int) * 15021833145523326130384210911593691917876485555921 = (2813911289282322033459589640295082065849616081 : Int) * 15021833145523326130384210911593691917876485555921 := rfl
  have hBridge19 : (q11EdgeS001G030082P03LogP1 * (q11EdgeS001G030082P03LogY ^ 2)) = q11EdgeS001G030082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 1 q11EdgeS001G030082P03LogP1 q11EdgeS001G030082P03LogP2 q11EdgeS001G030082P03LogP1_exact hBridge19
theorem q11EdgeS001G030082P03LogP3_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P03LogP3 := by
  have hBridge1 : q11EdgeS001G030082P03LogP3 = N3.frac (149267618114016635223876773104466830322158718559085075452692030714521) (58221635450378411567578771486408551593134732115025414207540700637597168281) := rfl
  have hBridge2 : q11EdgeS001G030082P03LogP2 = N3.frac (2813911289282322033459589640295082065849616081) (15021833145523326130384210911593691917876485555921) := rfl
  have hBridge3 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt4 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge8 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge10 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge9.trans hBridge8
  have hInt11 : (15021833145523326130384210911593691917876485555921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58221635450378411567578771486408551593134732115025414207540700637597168281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2813911289282322033459589640295082065849616081 : Int) * (53046312683185831719241 : Int) * (58221635450378411567578771486408551593134732115025414207540700637597168281 : Int) = (149267618114016635223876773104466830322158718559085075452692030714521 : Int) * 15021833145523326130384210911593691917876485555921 * 3875800968254604031865161 := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogP2 * (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (149267618114016635223876773104466830322158718559085075452692030714521) (58221635450378411567578771486408551593134732115025414207540700637597168281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58221635450378411567578771486408551593134732115025414207540700637597168281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58221635450378411567578771486408551593134732115025414207540700637597168281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149267618114016635223876773104466830322158718559085075452692030714521 : Int) * 58221635450378411567578771486408551593134732115025414207540700637597168281 = (149267618114016635223876773104466830322158718559085075452692030714521 : Int) * 58221635450378411567578771486408551593134732115025414207540700637597168281 := rfl
  have hBridge19 : (q11EdgeS001G030082P03LogP2 * (q11EdgeS001G030082P03LogY ^ 2)) = q11EdgeS001G030082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 2 q11EdgeS001G030082P03LogP2 q11EdgeS001G030082P03LogP3 q11EdgeS001G030082P03LogP2_exact hBridge19
theorem q11EdgeS001G030082P03LogP4_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P03LogP4 := by
  have hBridge1 : q11EdgeS001G030082P03LogP4 = N3.frac (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561) (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241) := rfl
  have hBridge2 : q11EdgeS001G030082P03LogP3 = N3.frac (149267618114016635223876773104466830322158718559085075452692030714521) (58221635450378411567578771486408551593134732115025414207540700637597168281) := rfl
  have hBridge3 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt4 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge8 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge10 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge9.trans hBridge8
  have hInt11 : (58221635450378411567578771486408551593134732115025414207540700637597168281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149267618114016635223876773104466830322158718559085075452692030714521 : Int) * (53046312683185831719241 : Int) * (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 : Int) = (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561 : Int) * 58221635450378411567578771486408551593134732115025414207540700637597168281 * 3875800968254604031865161 := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogP3 * (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561) (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561 : Int) * 225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 = (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561 : Int) * 225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 := rfl
  have hBridge19 : (q11EdgeS001G030082P03LogP3 * (q11EdgeS001G030082P03LogY ^ 2)) = q11EdgeS001G030082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 3 q11EdgeS001G030082P03LogP3 q11EdgeS001G030082P03LogP4 q11EdgeS001G030082P03LogP3_exact hBridge19
theorem q11EdgeS001G030082P03LogP5_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P03LogP5 := by
  have hBridge1 : q11EdgeS001G030082P03LogP5 = N3.frac (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201) (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801) := rfl
  have hBridge2 : q11EdgeS001G030082P03LogP4 = N3.frac (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561) (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241) := rfl
  have hBridge3 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt4 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge8 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge10 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge9.trans hBridge8
  have hInt11 : (225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7918096743950499835250455758844319084950267348215246707430461469196078840999222015093798561 : Int) * (53046312683185831719241 : Int) * (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 : Int) = (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201 : Int) * 225655471051943226647374132351640484168835033352272471357645864526649357377665325310852144418158241 * 3875800968254604031865161 := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogP4 * (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201) (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201 : Int) * 874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 = (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201 : Int) * 874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 := rfl
  have hBridge19 : (q11EdgeS001G030082P03LogP4 * (q11EdgeS001G030082P03LogY ^ 2)) = q11EdgeS001G030082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 4 q11EdgeS001G030082P03LogP4 q11EdgeS001G030082P03LogP5 q11EdgeS001G030082P03LogP4_exact hBridge19
theorem q11EdgeS001G030082P03LogP6_exact : (q11EdgeS001G030082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P03LogP6 := by
  have hBridge1 : q11EdgeS001G030082P03LogP6 = N3.frac (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441) (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961) := rfl
  have hBridge2 : q11EdgeS001G030082P03LogP5 = N3.frac (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201) (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801) := rfl
  have hBridge3 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hInt4 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge8 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge10 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge9.trans hBridge8
  have hInt11 : (874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (420025835735313836465880547352499672347991170364693514940643903882529538021439685265561652146429786201467961812201 : Int) * (53046312683185831719241 : Int) * (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 : Int) = (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441 : Int) * 874595693195070328863192925704986628500883526150704646477217616441658524492150296531489308112061101770096677871427672941801 * 3875800968254604031865161 := rfl
  have hBridge15 : (q11EdgeS001G030082P03LogP5 * (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441) (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441 : Int) * 3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 = (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441 : Int) * 3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 := rfl
  have hBridge19 : (q11EdgeS001G030082P03LogP5 * (q11EdgeS001G030082P03LogY ^ 2)) = q11EdgeS001G030082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03LogY ^ 2) 5 q11EdgeS001G030082P03LogP5 q11EdgeS001G030082P03LogP6 q11EdgeS001G030082P03LogP5_exact hBridge19
def q11EdgeS001G030082P03LogPositive : QI := ⟨((1265800737025 : Rat) / 1099511627776), ((632900368515 : Rat) / 549755813888)⟩
theorem q11EdgeS001G030082P03LogPositive_exact : logPos q11EdgeS001G030082P03LogArgument q11EdgeS001G030082P03LogK = q11EdgeS001G030082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P03LogArgument q11EdgeS001G030082P03LogK q11EdgeS001G030082P03LogDown q11EdgeS001G030082P03LogUp q11EdgeS001G030082P03LogY q11EdgeS001G030082P03LogH0 q11EdgeS001G030082P03LogP6 q11EdgeS001G030082P03LogPositive
    q11EdgeS001G030082P03LogDown_exact q11EdgeS001G030082P03LogUp_exact q11EdgeS001G030082P03LogY_exact q11EdgeS001G030082P03LogH0_exact q11EdgeS001G030082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03LogDown = N3.frac (869193776355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P03LogUp = N3.frac (217298444089) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G030082P03LogY = N3.frac (-230317851421) (1968705404131) := rfl
  have hBridge7 : q11EdgeS001G030082P03LogH0 = N3.frac (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084) (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495) := rfl
  have hBridge8 : q11EdgeS001G030082P03LogP6 = N3.frac (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441) (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (869193776355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869193776354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1968705404131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968705404130 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-230317851421 : Int) * 1 < (0 : Int) * 1968705404131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230317851420 rfl
  have hBridge16 : q11EdgeS001G030082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082P03LogY) = N3.frac (230317851421) (1968705404131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-230317851421) (1968705404131))
  have hInt18 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-230317851421 : Int) * (434916329081871143550924551986333482320992021559507184891018818113273940062839481393456372938097250338923205589915604682336084 : Int) * (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) = (-100168994462045139385029203311569345403763770650869004519711648227528050875264323078950778944002247734008756758187218895155654097898975364 : Int) * 1968705404131 * 432924868131559812787280498223968381107937345444598800006222720138620969623614396783087207515470245376197855546356698106191495 := rfl
  have hBridge22 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0) = N3.frac (-100168994462045139385029203311569345403763770650869004519711648227528050875264323078950778944002247734008756758187218895155654097898975364) (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-100168994462045139385029203311569345403763770650869004519711648227528050875264323078950778944002247734008756758187218895155654097898975364 : Int) * (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) = (-200337988924090278770058406623138690807527541301738009039423296455056101750528646157901557888004495468017513516374437790311308195797950728 : Int) * 1 * 852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) = N3.frac (-200337988924090278770058406623138690807527541301738009039423296455056101750528646157901557888004495468017513516374437790311308195797950728) (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6673436536213945908511158557631472715874310498074592052119205049883861718249224581269894945438785934467836438549308979103412107555671408759346696117951526083891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230317851421 : Int) * (22280821817431907117485758401435035542578041535059971723425287435557922751594883121376580905604477798415759780946628420586824445800259441 : Int) * (6673436536213945908511158557631472715874310498074592052119205049883861718249224581269894945438785934467836438549308979103412107555671408759346696117951526083891 : Int) = (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * 1968705404131 * 3389758834516760183175411740595544064375562726723430752018414036602832162213262034617728726925292409691898795072170298644112320643222399949832494961 := rfl
  have hBridge32 : ((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) = N3.frac (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661) (6673436536213945908511158557631472715874310498074592052119205049883861718249224581269894945438785934467836438549308979103412107555671408759346696117951526083891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1968705404131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-230317851421 : Int) * (-230317851421 : Int) * (3875800968254604031865161 : Int) = (53046312683185831719241 : Int) * 1968705404131 * 1968705404131 := rfl
  have hBridge37 : (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) = N3.frac (53046312683185831719241) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082P03LogY ^ 2) = (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogY) := pow_two q11EdgeS001G030082P03LogY
  have hBridge39 : (q11EdgeS001G030082P03LogY ^ 2) = N3.frac (53046312683185831719241) (3875800968254604031865161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3875800968254604031865161 - (53046312683185831719241 : Int) * 1) * (3875800968254604031865161 : Int) = (3822754655571418200145920 : Int) * 1 * 3875800968254604031865161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2)) = N3.frac (3822754655571418200145920) (3875800968254604031865161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6673436536213945908511158557631472715874310498074592052119205049883861718249224581269894945438785934467836438549308979103412107555671408759346696117951526083891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3875800968254604031865161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6582100266867065715100343620055188936292979835618908786998759446830101289108144654613658064447643291612863913539849728530206514313954797815594208566441431531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3822754655571418200145920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * 3875800968254604031865161 * (6582100266867065715100343620055188936292979835618908786998759446830101289108144654613658064447643291612863913539849728530206514313954797815594208566441431531520 : Int) = (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * 6673436536213945908511158557631472715874310498074592052119205049883861718249224581269894945438785934467836438549308979103412107555671408759346696117951526083891 * (3822754655571418200145920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))) = N3.frac (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661) (6582100266867065715100343620055188936292979835618908786998759446830101289108144654613658064447643291612863913539849728530206514313954797815594208566441431531520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6582100266867065715100343620055188936292979835618908786998759446830101289108144654613658064447643291612863913539849728530206514313954797815594208566441431531520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * (3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 : Int) = (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * 1 * 6582100266867065715100343620055188936292979835618908786998759446830101289108144654613658064447643291612863913539849728530206514313954797815594208566441431531520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2)))) = N3.frac (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661) (3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G030082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G030082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217298444089 : Int) * 1099511627776 - (869193776355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G030082P03LogUp - q11EdgeS001G030082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869193776355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (869193776355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (869193776355 : Int) = (1 : Int) * 1099511627776 * (869193776355 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082P03LogUp - q11EdgeS001G030082P03LogDown) / q11EdgeS001G030082P03LogDown) = N3.frac (1) (869193776355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21720930880661316859831133946182123489766833457542398997095906174539334254056877360225071612677222862322450914681504104149681497236050832791460888269256724054016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-200337988924090278770058406623138690807527541301738009039423296455056101750528646157901557888004495468017513516374437790311308195797950728 : Int) * 3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 - (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * 852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845) * (21720930880661316859831133946182123489766833457542398997095906174539334254056877360225071612677222862322450914681504104149681497236050832791460888269256724054016 : Int) = (-5105619865683077881060943854774210418682065960782350770428400747327162893470956627185917155835073727290110779345575186103497991904519111501384213158500147871561 : Int) * 852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 * 3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) = N3.frac (-5105619865683077881060943854774210418682065960782350770428400747327162893470956627185917155835073727290110779345575186103497991904519111501384213158500147871561) (21720930880661316859831133946182123489766833457542398997095906174539334254056877360225071612677222862322450914681504104149681497236050832791460888269256724054016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21720930880661316859831133946182123489766833457542398997095906174539334254056877360225071612677222862322450914681504104149681497236050832791460888269256724054016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5105619865683077881060943854774210418682065960782350770428400747327162893470956627185917155835073727290110779345575186103497991904519111501384213158500147871561 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 21720930880661316859831133946182123489766833457542398997095906174539334254056877360225071612677222862322450914681504104149681497236050832791460888269256724054016) * (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 : Int) = (11923782411791136492486100401184204645030525065942365268350164146030696447246435274675330216117651278044519851606873267693670764312873528468323564586100961642915229829705978147 : Int) * 21720930880661316859831133946182123489766833457542398997095906174539334254056877360225071612677222862322450914681504104149681497236050832791460888269256724054016 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogK : Rat) * L2.lo)) = N3.frac (11923782411791136492486100401184204645030525065942365268350164146030696447246435274675330216117651278044519851606873267693670764312873528468323564586100961642915229829705978147) (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-200337988924090278770058406623138690807527541301738009039423296455056101750528646157901557888004495468017513516374437790311308195797950728 : Int) * 3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 + (5131671008885057171269757294585216989279343489569109329720326656777047764541225781533072070005997743767814150412893071303612130338034821375490515661 : Int) * 852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845) * (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 : Int) = (-25528099328076699118718305500567248111967705482619317181830442520874272908007497983469864877594185879830158045639200196590239016816557156904610767581718365324179 : Int) * 852301527473302344108781754792472699479667617195336232437408345565297908343888855979757487217560109857853333331605723149828489517250065845 * 3291050133433532857550171810027594468146489917809454393499379723415050644554072327306829032223821645806431956769924864265103257156977398907797104283220715765760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) = N3.frac (-25528099328076699118718305500567248111967705482619317181830442520874272908007497983469864877594185879830158045639200196590239016816557156904610767581718365324179) (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869193776355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-25528099328076699118718305500567248111967705482619317181830442520874272908007497983469864877594185879830158045639200196590239016816557156904610767581718365324179 : Int) * 869193776355 + (1 : Int) * 108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080) * (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 : Int) = (-25528099327951750393407886587933482363803945303035726487164058602383221449065190274922990572471475268353317641713742369589105506703449753112033304604587814536083 : Int) * 108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 * 869193776355 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogUp - q11EdgeS001G030082P03LogDown) / q11EdgeS001G030082P03LogDown)) = N3.frac (-25528099327951750393407886587933482363803945303035726487164058602383221449065190274922990572471475268353317641713742369589105506703449753112033304604587814536083) (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-25528099327951750393407886587933482363803945303035726487164058602383221449065190274922990572471475268353317641713742369589105506703449753112033304604587814536083 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080) * (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 : Int) = (11923782411835352554279813207384631023109433589534155334103682581397137888616498286107213889713505287834891457588786432743377124363643415003623302150213952322621479913886101213 : Int) * 108604654403306584299155669730910617448834167287711994985479530872696671270284386801125358063386114311612254573407520520748407486180254163957304441346283620270080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogUp - q11EdgeS001G030082P03LogDown) / q11EdgeS001G030082P03LogDown)) + ((q11EdgeS001G030082P03LogK : Rat) * L2.hi)) = N3.frac (11923782411835352554279813207384631023109433589534155334103682581397137888616498286107213889713505287834891457588786432743377124363643415003623302150213952322621479913886101213) (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265800737025 : Int) * 10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 ≤ (11923782411791136492486100401184204645030525065942365268350164146030696447246435274675330216117651278044519851606873267693670764312873528468323564586100961642915229829705978147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1723401616233362805670787592114519843196543319368709662669186525493028909026683878273067096771153518856588136927311065073919670547794164521747754628132408041171311886254211072 rfl
  have hInt115 : (11923782411791136492486100401184204645030525065942365268350164146030696447246435274675330216117651278044519851606873267693670764312873528468323564586100961642915229829705978147 : Int) * 1099511627776 < ((1265800737025 : Int)+1) * 10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633945338427680771442904665853487954887159463044009585671375424494065137593149762886501505160047873470935530733165669158830982354833223856138487413100999958828688113745788927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogK : Rat) * L2.lo))) = N3.frac (1265800737025) 1099511627776 := root129_rdn_cert (1265800737025 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265800737030 : Int)-1) * 10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 < (11923782411835352554279813207384631023109433589534155334103682581397137888616498286107213889713505287834891457588786432743377124363643415003623302150213952322621479913886101213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8910087874238558365303651227031203198671725536034959538287614970926302017706263814890906158514472974651136384772196018384853005367523944193690330294534455618995450567918092287 rfl
  have hInt119 : (11923782411835352554279813207384631023109433589534155334103682581397137888616498286107213889713505287834891457588786432743377124363643415003623302150213952322621479913886101213 : Int) * 1099511627776 ≤ (1265800737030 : Int) * 10357346954661043577113692257968007798083702782412719248340561949987094046619833641159568601931201392327523667660476734232750652902627388377886242041233408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1447259080422485211810041030936804599411977246377759710052946979060792028913569826268662443416728417676387282888280715847897647535103444184195911746698952381004549432081907712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogUp - q11EdgeS001G030082P03LogDown) / q11EdgeS001G030082P03LogDown)) + ((q11EdgeS001G030082P03LogK : Rat) * L2.hi))) = N3.frac (1265800737030) 1099511627776 := root129_rup_cert (1265800737030 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082P03LogPositive.lo = N3.frac (1265800737025) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G030082P03LogPositive.hi = N3.frac (632900368515) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265800737025 : Int) * 1099511627776 = (1265800737025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogK : Rat) * L2.lo))) = q11EdgeS001G030082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265800737030 : Int) * 549755813888 = (632900368515 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082P03LogY * q11EdgeS001G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P03LogY) * q11EdgeS001G030082P03LogP6) / ((1 : Rat) - (q11EdgeS001G030082P03LogY ^ 2))))) + ((q11EdgeS001G030082P03LogUp - q11EdgeS001G030082P03LogDown) / q11EdgeS001G030082P03LogDown)) + ((q11EdgeS001G030082P03LogK : Rat) * L2.hi))) = q11EdgeS001G030082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082P03LogValue : QI := ⟨((1265800737025 : Rat) / 1099511627776), ((632900368515 : Rat) / 549755813888)⟩
theorem q11EdgeS001G030082P03LogValue_exact : logI q11EdgeS001G030082P03LogArgument = q11EdgeS001G030082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P03LogArgument q11EdgeS001G030082P03LogK q11EdgeS001G030082P03LogPositive q11EdgeS001G030082P03LogValue q11EdgeS001G030082P03LogK_exact q11EdgeS001G030082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03LogArgument = N3.frac (7951657423625293251810673957843677758881) (2514669350840045155500474656701126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2514669350840045155500474656701126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2514669350840045155500474656701126562499 rfl
  have hInt7 : (0 : Int) * 2514669350840045155500474656701126562500 < (7951657423625293251810673957843677758881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7951657423625293251810673957843677758880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P03LogPositive.lo = N3.frac (1265800737025) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082P03LogPositive.hi = N3.frac (632900368515) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G030082P03LogValue.lo = N3.frac (1265800737025) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082P03LogValue.hi = N3.frac (632900368515) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265800737025 : Int) * 1099511627776 = (1265800737025 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082P03LogPositive.lo = q11EdgeS001G030082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (632900368515 : Int) * 549755813888 = (632900368515 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G030082P03LogPositive.hi = q11EdgeS001G030082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P03AtanMagnitude : Rat := ((88956449519836285359 : Rat) / 6197379482500000000)
def q11EdgeS001G030082P03AtanReduced : Rat := ((6197379482500000000 : Rat) / 88956449519836285359)
def q11EdgeS001G030082P03AtanRatio : Rat := ((6197379482500000000 : Rat) / 88956449519836285359)
def q11EdgeS001G030082P03AtanDown : Rat := ((598439851 : Rat) / 8589934592)
def q11EdgeS001G030082P03AtanUp : Rat := ((76600300929 : Rat) / 1099511627776)
def q11EdgeS001G030082P03AtanIndex : Nat := 0
theorem q11EdgeS001G030082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P03AtanArgument = q11EdgeS001G030082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P03AtanArgument = N3.frac (88956449519836285359) (6197379482500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6197379482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6197379482499999999 rfl
  have hInt5 : (0 : Int) * 6197379482500000000 ≤ (88956449519836285359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88956449519836285359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P03AtanMagnitude = N3.frac (88956449519836285359) (6197379482500000000) := rfl
  have hInt8 : (6197379482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6197379482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88956449519836285359 : Int) * 6197379482500000000 = (88956449519836285359 : Int) * 6197379482500000000 := rfl
  have hBridge11 : q11EdgeS001G030082P03AtanArgument = q11EdgeS001G030082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P03AtanMagnitude = q11EdgeS001G030082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P03AtanMagnitude = N3.frac (88956449519836285359) (6197379482500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6197379482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6197379482499999999 rfl
  have hInt5 : (1 : Int) * 6197379482500000000 < (88956449519836285359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82759070037336285358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6197379482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6197379482500000000 * (88956449519836285359 : Int) = (6197379482500000000 : Int) * 1 * (88956449519836285359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P03AtanMagnitude) = N3.frac (6197379482500000000) (88956449519836285359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P03AtanReduced = N3.frac (6197379482500000000) (88956449519836285359) := rfl
  have hInt14 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6197379482500000000 : Int) * 88956449519836285359 = (6197379482500000000 : Int) * 88956449519836285359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P03AtanMagnitude) = q11EdgeS001G030082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P03AtanIndex_exact : atIdx q11EdgeS001G030082P03AtanReduced = q11EdgeS001G030082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P03AtanReduced = N3.frac (6197379482500000000) (88956449519836285359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (88956449519836285359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88956449519836285358 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6197379482500000000 : Int) * 8 < (1 : Int) * 88956449519836285359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39377413659836285358 rfl
  have hBridge13 : q11EdgeS001G030082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P03AtanIndex]
theorem q11EdgeS001G030082P03AtanRatio_exact : (q11EdgeS001G030082P03AtanReduced - (q11EdgeS001G030082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P03AtanReduced * ((q11EdgeS001G030082P03AtanIndex : Rat) / 4)) = q11EdgeS001G030082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P03AtanReduced = N3.frac (6197379482500000000) (88956449519836285359) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6197379482500000000 : Int) * 1 - (0 : Int) * 88956449519836285359) * (88956449519836285359 : Int) = (6197379482500000000 : Int) * 88956449519836285359 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P03AtanReduced - ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6197379482500000000) (88956449519836285359) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6197379482500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88956449519836285359 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P03AtanReduced * ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P03AtanReduced * ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6197379482500000000 : Int) * 1 * (88956449519836285359 : Int) = (6197379482500000000 : Int) * 88956449519836285359 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P03AtanReduced - ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P03AtanReduced * ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6197379482500000000) (88956449519836285359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P03AtanRatio = N3.frac (6197379482500000000) (88956449519836285359) := rfl
  have hInt35 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (88956449519836285359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6197379482500000000 : Int) * 88956449519836285359 = (6197379482500000000 : Int) * 88956449519836285359 := rfl
  have hBridge38 : ((q11EdgeS001G030082P03AtanReduced - ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P03AtanReduced * ((q11EdgeS001G030082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P03AtanDown_exact : rdn q11EdgeS001G030082P03AtanRatio = q11EdgeS001G030082P03AtanDown := by
  have hBridge1 : q11EdgeS001G030082P03AtanRatio = N3.frac (6197379482500000000) (88956449519836285359) := rfl
  have hInt2 : 0 < (88956449519836285359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76600300928 : Int) * 88956449519836285359 ≤ (6197379482500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43258942126919486848 rfl
  have hInt4 : (6197379482500000000 : Int) * 1099511627776 < ((76600300928 : Int)+1) * 88956449519836285359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45697507392916798510 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P03AtanRatio) = N3.frac (76600300928) 1099511627776 := root129_rdn_cert (76600300928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76600300928 : Int) * 8589934592 = (598439851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P03AtanRatio) = q11EdgeS001G030082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P03AtanUp_exact : rup q11EdgeS001G030082P03AtanRatio = q11EdgeS001G030082P03AtanUp := by
  have hBridge1 : q11EdgeS001G030082P03AtanRatio = N3.frac (6197379482500000000) (88956449519836285359) := rfl
  have hInt2 : 0 < (88956449519836285359 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76600300929 : Int)-1) * 88956449519836285359 < (6197379482500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43258942126919486847 rfl
  have hInt4 : (6197379482500000000 : Int) * 1099511627776 ≤ (76600300929 : Int) * 88956449519836285359 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45697507392916798511 rfl
  have hBridge5 : (rup q11EdgeS001G030082P03AtanRatio) = N3.frac (76600300929) 1099511627776 := root129_rup_cert (76600300929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P03AtanUp = N3.frac (76600300929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76600300929 : Int) * 1099511627776 = (76600300929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P03AtanRatio) = q11EdgeS001G030082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P03AtanH0 : Rat := ((7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS001G030082P03AtanH1 : Rat := ((34138045118926763635936763920952878263250539098851926997067037942981256768955329883 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS001G030082P03AtanH2 : Rat := ((277440471175478976060940420764486662021758948235099329546613197 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS001G030082P03AtanH3 : Rat := ((536980597564901332202901269750501945444239 : Rat) / (693 * 2 ^ 132))
def q11EdgeS001G030082P03AtanH4 : Rat := ((808433566945836151295 : Rat) / (99 * 2 ^ 66))
def q11EdgeS001G030082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P03AtanP1 : Rat := ((358130255264902201 : Rat) / (1 * 2 ^ 66))
def q11EdgeS001G030082P03AtanP2 : Rat := ((128257279736104010658555686094644401 : Rat) / (1 * 2 ^ 132))
def q11EdgeS001G030082P03AtanP3 : Rat := ((45932812331472897740037917381153814191988651137226601 : Rat) / (1 * 2 ^ 198))
def q11EdgeS001G030082P03AtanP4 : Rat := ((16449929805305236477955815244565517808523315887883832862185734640648801 : Rat) / (1 * 2 ^ 264))
def q11EdgeS001G030082P03AtanP5 : Rat := ((5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001 : Rat) / (1 * 2 ^ 330))
def q11EdgeS001G030082P03AtanP6 : Rat := ((2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS001G030082P03AtanH6_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 6 0 = q11EdgeS001G030082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P03AtanH5_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 5 1 = q11EdgeS001G030082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-358130255264902201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH6)) = q11EdgeS001G030082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P03AtanDown ^ 2) 5 0 q11EdgeS001G030082P03AtanH6 q11EdgeS001G030082P03AtanH5 q11EdgeS001G030082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_541526b50d0095ce : q11EdgeS001G030082P03AtanH4 = N3.frac (808433566945836151295) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanH4_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 4 2 = q11EdgeS001G030082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH4 = N3.frac (808433566945836151295) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_541526b50d0095ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-358130255264902201 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-358130255264902201 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH5) = N3.frac (-358130255264902201) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-358130255264902201 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (808433566945836151295 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH5)) = N3.frac (808433566945836151295) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (808433566945836151295 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (808433566945836151295 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH5)) = q11EdgeS001G030082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P03AtanDown ^ 2) 4 1 q11EdgeS001G030082P03AtanH5 q11EdgeS001G030082P03AtanH4 q11EdgeS001G030082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_593cb108c5f3cf31 : q11EdgeS001G030082P03AtanH3 = N3.frac (536980597564901332202901269750501945444239) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanH3_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 3 3 = q11EdgeS001G030082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH3 = N3.frac (536980597564901332202901269750501945444239) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_593cb108c5f3cf31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P03AtanH4 = N3.frac (808433566945836151295) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_541526b50d0095ce
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-358130255264902201 : Int) * (808433566945836151295 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-289524519695027703297729774488414500295 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH4) = N3.frac (-289524519695027703297729774488414500295) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-289524519695027703297729774488414500295 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (536980597564901332202901269750501945444239 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH4)) = N3.frac (536980597564901332202901269750501945444239) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (536980597564901332202901269750501945444239 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (536980597564901332202901269750501945444239 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH4)) = q11EdgeS001G030082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P03AtanDown ^ 2) 3 2 q11EdgeS001G030082P03AtanH4 q11EdgeS001G030082P03AtanH3 q11EdgeS001G030082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04dbd0012fbc5cc3 : q11EdgeS001G030082P03AtanH2 = N3.frac (277440471175478976060940420764486662021758948235099329546613197) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanH2_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 2 4 = q11EdgeS001G030082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH2 = N3.frac (277440471175478976060940420764486662021758948235099329546613197) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_04dbd0012fbc5cc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P03AtanH3 = N3.frac (536980597564901332202901269750501945444239) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_593cb108c5f3cf31
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-358130255264902201 : Int) * (536980597564901332202901269750501945444239 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-192308998478217835340902346723951773042544087553905833870039 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH3) = N3.frac (-192308998478217835340902346723951773042544087553905833870039) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-192308998478217835340902346723951773042544087553905833870039 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (277440471175478976060940420764486662021758948235099329546613197 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH3)) = N3.frac (277440471175478976060940420764486662021758948235099329546613197) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (277440471175478976060940420764486662021758948235099329546613197 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (277440471175478976060940420764486662021758948235099329546613197 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH3)) = q11EdgeS001G030082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P03AtanDown ^ 2) 2 3 q11EdgeS001G030082P03AtanH3 q11EdgeS001G030082P03AtanH2 q11EdgeS001G030082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c94bd6ee690665e1 : q11EdgeS001G030082P03AtanH1 = N3.frac (34138045118926763635936763920952878263250539098851926997067037942981256768955329883) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanH1_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 1 5 = q11EdgeS001G030082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH1 = N3.frac (34138045118926763635936763920952878263250539098851926997067037942981256768955329883) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_c94bd6ee690665e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P03AtanH2 = N3.frac (277440471175478976060940420764486662021758948235099329546613197) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_04dbd0012fbc5cc3
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-358130255264902201 : Int) * (277440471175478976060940420764486662021758948235099329546613197 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-99359826762889026904704926415962330804329967084674978119780496478497402980946597 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH2) = N3.frac (-99359826762889026904704926415962330804329967084674978119780496478497402980946597) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-99359826762889026904704926415962330804329967084674978119780496478497402980946597 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (34138045118926763635936763920952878263250539098851926997067037942981256768955329883 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH2)) = N3.frac (34138045118926763635936763920952878263250539098851926997067037942981256768955329883) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (34138045118926763635936763920952878263250539098851926997067037942981256768955329883 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (34138045118926763635936763920952878263250539098851926997067037942981256768955329883 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH2)) = q11EdgeS001G030082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P03AtanDown ^ 2) 1 4 q11EdgeS001G030082P03AtanH2 q11EdgeS001G030082P03AtanH1 q11EdgeS001G030082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d61b9a1e123e5c10 : q11EdgeS001G030082P03AtanH0 = N3.frac (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanH0_exact : hsum (-q11EdgeS001G030082P03AtanDown ^ 2) 0 6 = q11EdgeS001G030082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge8 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (-358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P03AtanH0 = N3.frac (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_d61b9a1e123e5c10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P03AtanH1 = N3.frac (34138045118926763635936763920952878263250539098851926997067037942981256768955329883) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_c94bd6ee690665e1
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-358130255264902201 : Int) * (34138045118926763635936763920952878263250539098851926997067037942981256768955329883 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-12225866812685990477103766871852065594879680165579436044423434585228931842532695794450325521687772483 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH1) = N3.frac (-12225866812685990477103766871852065594879680165579436044423434585228931842532695794450325521687772483) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-12225866812685990477103766871852065594879680165579436044423434585228931842532695794450325521687772483 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH1)) = N3.frac (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P03AtanDown ^ 2)) * q11EdgeS001G030082P03AtanH1)) = q11EdgeS001G030082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P03AtanDown ^ 2) 0 5 q11EdgeS001G030082P03AtanH1 q11EdgeS001G030082P03AtanH0 q11EdgeS001G030082P03AtanH1_exact hBridge33
theorem q11EdgeS001G030082P03AtanP0_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ad9c071ea3dcd19 : q11EdgeS001G030082P03AtanP1 = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanP1_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP1 = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_7ad9c071ea3dcd19
  have hBridge2 : q11EdgeS001G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge10 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (358130255264902201 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03AtanP0 * (q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358130255264902201 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (358130255264902201 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P03AtanP0 * (q11EdgeS001G030082P03AtanDown ^ 2)) = q11EdgeS001G030082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03AtanDown ^ 2) 0 q11EdgeS001G030082P03AtanP0 q11EdgeS001G030082P03AtanP1 q11EdgeS001G030082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0dfbc11300ad86ee : q11EdgeS001G030082P03AtanP2 = N3.frac (128257279736104010658555686094644401) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanP2_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP2 = N3.frac (128257279736104010658555686094644401) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_0dfbc11300ad86ee
  have hBridge2 : q11EdgeS001G030082P03AtanP1 = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_7ad9c071ea3dcd19
  have hBridge3 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge10 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358130255264902201 : Int) * (358130255264902201 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (128257279736104010658555686094644401 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03AtanP1 * (q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (128257279736104010658555686094644401) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128257279736104010658555686094644401 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (128257279736104010658555686094644401 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P03AtanP1 * (q11EdgeS001G030082P03AtanDown ^ 2)) = q11EdgeS001G030082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03AtanDown ^ 2) 1 q11EdgeS001G030082P03AtanP1 q11EdgeS001G030082P03AtanP2 q11EdgeS001G030082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bac8bf00134ac0dc : q11EdgeS001G030082P03AtanP3 = N3.frac (45932812331472897740037917381153814191988651137226601) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanP3_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP3 = N3.frac (45932812331472897740037917381153814191988651137226601) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_bac8bf00134ac0dc
  have hBridge2 : q11EdgeS001G030082P03AtanP2 = N3.frac (128257279736104010658555686094644401) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_0dfbc11300ad86ee
  have hBridge3 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge10 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128257279736104010658555686094644401 : Int) * (358130255264902201 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (45932812331472897740037917381153814191988651137226601 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03AtanP2 * (q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (45932812331472897740037917381153814191988651137226601) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45932812331472897740037917381153814191988651137226601 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (45932812331472897740037917381153814191988651137226601 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P03AtanP2 * (q11EdgeS001G030082P03AtanDown ^ 2)) = q11EdgeS001G030082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03AtanDown ^ 2) 2 q11EdgeS001G030082P03AtanP2 q11EdgeS001G030082P03AtanP3 q11EdgeS001G030082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5ed4076e59be8aa : q11EdgeS001G030082P03AtanP4 = N3.frac (16449929805305236477955815244565517808523315887883832862185734640648801) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanP4_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP4 = N3.frac (16449929805305236477955815244565517808523315887883832862185734640648801) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_c5ed4076e59be8aa
  have hBridge2 : q11EdgeS001G030082P03AtanP3 = N3.frac (45932812331472897740037917381153814191988651137226601) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_bac8bf00134ac0dc
  have hBridge3 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge10 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45932812331472897740037917381153814191988651137226601 : Int) * (358130255264902201 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (16449929805305236477955815244565517808523315887883832862185734640648801 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03AtanP3 * (q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (16449929805305236477955815244565517808523315887883832862185734640648801) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16449929805305236477955815244565517808523315887883832862185734640648801 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (16449929805305236477955815244565517808523315887883832862185734640648801 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P03AtanP3 * (q11EdgeS001G030082P03AtanDown ^ 2)) = q11EdgeS001G030082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03AtanDown ^ 2) 3 q11EdgeS001G030082P03AtanP3 q11EdgeS001G030082P03AtanP4 q11EdgeS001G030082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb379bb209006e76 : q11EdgeS001G030082P03AtanP5 = N3.frac (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanP5_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP5 = N3.frac (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_fb379bb209006e76
  have hBridge2 : q11EdgeS001G030082P03AtanP4 = N3.frac (16449929805305236477955815244565517808523315887883832862185734640648801) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_c5ed4076e59be8aa
  have hBridge3 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge10 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16449929805305236477955815244565517808523315887883832862185734640648801 : Int) * (358130255264902201 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03AtanP4 * (q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P03AtanP4 * (q11EdgeS001G030082P03AtanDown ^ 2)) = q11EdgeS001G030082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03AtanDown ^ 2) 4 q11EdgeS001G030082P03AtanP4 q11EdgeS001G030082P03AtanP5 q11EdgeS001G030082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6eced02c867f45ae : q11EdgeS001G030082P03AtanP6 = N3.frac (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanP6_exact : (q11EdgeS001G030082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P03AtanP6 = N3.frac (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_6eced02c867f45ae
  have hBridge2 : q11EdgeS001G030082P03AtanP5 = N3.frac (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_fb379bb209006e76
  have hBridge3 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (598439851 : Int) * (598439851 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (358130255264902201 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P03AtanDown ^ 2) = (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanDown) := pow_two q11EdgeS001G030082P03AtanDown
  have hBridge10 : (q11EdgeS001G030082P03AtanDown ^ 2) = N3.frac (358130255264902201) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5891217560263687304406476612105119696008255248555911411830653561727019244684066452911001 : Int) * (358130255264902201 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P03AtanP5 * (q11EdgeS001G030082P03AtanDown ^ 2)) = N3.frac (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P03AtanP5 * (q11EdgeS001G030082P03AtanDown ^ 2)) = q11EdgeS001G030082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P03AtanDown ^ 2) 5 q11EdgeS001G030082P03AtanP5 q11EdgeS001G030082P03AtanP6 q11EdgeS001G030082P03AtanP5_exact hBridge19
def q11EdgeS001G030082P03AtanSeries : QI := ⟨((4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Rat) / (45045 * 2 ^ 429)), ((4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS001G030082P03AtanShifted : QI := ⟨((4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Rat) / (45045 * 2 ^ 429)), ((4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS001G030082P03AtanPositive : QI := ⟨((1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809 : Rat) / (859165191650390625 * 2 ^ 429)), ((1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863 : Rat) / (859165191650390625 * 2 ^ 429))⟩
def q11EdgeS001G030082P03AtanValue : QI := ⟨((1650632093907 : Rat) / 1099511627776), ((1650632093909 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e6bae5dc36e59a61 : q11EdgeS001G030082P03AtanSeries.lo = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29dd0b57268b1931 : q11EdgeS001G030082P03AtanSeries.hi = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanSeries_exact : atser q11EdgeS001G030082P03AtanRatio = q11EdgeS001G030082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P03AtanRatio q11EdgeS001G030082P03AtanDown q11EdgeS001G030082P03AtanUp q11EdgeS001G030082P03AtanH0 q11EdgeS001G030082P03AtanP6 q11EdgeS001G030082P03AtanSeries
    q11EdgeS001G030082P03AtanDown_exact q11EdgeS001G030082P03AtanUp_exact q11EdgeS001G030082P03AtanH0_exact q11EdgeS001G030082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03AtanDown = N3.frac (598439851) (8589934592) := rfl
  have hBridge5 : q11EdgeS001G030082P03AtanUp = N3.frac (76600300929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P03AtanH0 = N3.frac (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_d61b9a1e123e5c10
  have hBridge7 : q11EdgeS001G030082P03AtanP6 = N3.frac (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_6eced02c867f45ae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (598439851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598439851 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (598439851 : Int) * (7566597894560450327473616450090705965353852397879401656170871716625258210383304878175022832863193727677 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (4528153716597669604466212234823431014391170591262941843088049700637333746258311624182633816020247557775158456127 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanH0) = N3.frac (4528153716597669604466212234823431014391170591262941843088049700637333746258311624182633816020247557775158456127) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (598439851 : Int) * (2109823248678308699851055000057775256738628385111454665188584981432913210258588872304129033441642022013201 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) = N3.frac (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) / (13 : Rat)) = N3.frac (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((4528153716597669604466212234823431014391170591262941843088049700637333746258311624182633816020247557775158456127 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanH0) - ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) / (13 : Rat))) = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((4528153716597669604466212234823431014391170591262941843088049700637333746258311624182633816020247557775158456127 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (1262602310575383005270869076427380016034151516730469548228711683189550348043081596211941005457590268848918726473051 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (4343544022297689373940203286483072446254207140331297881974910051374976456973806729830235953919435696934686128898152772791930082585779 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanH0) + ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) / (13 : Rat))) = N3.frac (4343544022297689373940203286483072446254207140331297881974910051374976456973806729830235953919435696934686128898152772791930082585779) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76600300929 : Int) * 8589934592 - (598439851 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS001G030082P03AtanUp - q11EdgeS001G030082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4343544022297689373940203286483072446254207140331297881974910051374976456973806729830235953919435696934686128898152772791930082585779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanH0) + ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P03AtanUp - q11EdgeS001G030082P03AtanDown)) = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P03AtanSeries.lo = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_e6bae5dc36e59a61
  have hBridge52 : q11EdgeS001G030082P03AtanSeries.hi = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_29dd0b57268b1931
  have hInt53 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanH0) - ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) / (13 : Rat))) = q11EdgeS001G030082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanH0) + ((q11EdgeS001G030082P03AtanDown * q11EdgeS001G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P03AtanUp - q11EdgeS001G030082P03AtanDown)) = q11EdgeS001G030082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4d2dba6574f0c3b : q11EdgeS001G030082P03AtanShifted.lo = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8fa1f3758bb35868 : q11EdgeS001G030082P03AtanShifted.hi = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanShifted_exact : atanS q11EdgeS001G030082P03AtanReduced = q11EdgeS001G030082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P03AtanReduced q11EdgeS001G030082P03AtanRatio q11EdgeS001G030082P03AtanIndex q11EdgeS001G030082P03AtanSeries q11EdgeS001G030082P03AtanShifted
    q11EdgeS001G030082P03AtanIndex_exact q11EdgeS001G030082P03AtanRatio_exact q11EdgeS001G030082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03AtanSeries.lo = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_e6bae5dc36e59a61
  have hBridge5 : q11EdgeS001G030082P03AtanSeries.hi = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_29dd0b57268b1931
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P03AtanSeries.lo) = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * 1) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * 1 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P03AtanSeries.hi) = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P03AtanShifted.lo = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f4d2dba6574f0c3b
  have hBridge17 : q11EdgeS001G030082P03AtanShifted.hi = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_8fa1f3758bb35868
  have hInt18 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P03AtanSeries.lo) = q11EdgeS001G030082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P03AtanSeries.hi) = q11EdgeS001G030082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_270a7e5675204b28 : q11EdgeS001G030082P03AtanPositive.lo = N3.frac (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b06fbbbe876512a6 : q11EdgeS001G030082P03AtanPositive.hi = N3.frac (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P03AtanPositive_exact : atanP q11EdgeS001G030082P03AtanMagnitude = q11EdgeS001G030082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P03AtanMagnitude q11EdgeS001G030082P03AtanReduced q11EdgeS001G030082P03AtanShifted q11EdgeS001G030082P03AtanPositive
    q11EdgeS001G030082P03AtanReduced_exact q11EdgeS001G030082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03AtanMagnitude = N3.frac (88956449519836285359) (6197379482500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6197379482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6197379482499999999 rfl
  have hInt7 : (1 : Int) * 6197379482500000000 < (88956449519836285359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82759070037336285358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P03AtanShifted.lo = N3.frac (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f4d2dba6574f0c3b
  have hBridge24 : q11EdgeS001G030082P03AtanShifted.hi = N3.frac (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_8fa1f3758bb35868
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (4343544022354485001751934144598819945816158151014492021348929764820023845018422683020542893183152676885127441699437078642277939440819 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809 : Int) * 100000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P03AtanShifted.hi) = N3.frac (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) - (4343544022297680624106190999078845919131507498587786765304899109221007232001842226246324015363973948183518307797589649785155624342349 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) = (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863 : Int) * 200000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P03AtanShifted.lo) = N3.frac (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P03AtanPositive.lo = N3.frac (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_270a7e5675204b28
  have hBridge46 : q11EdgeS001G030082P03AtanPositive.hi = N3.frac (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b06fbbbe876512a6
  have hInt47 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P03AtanShifted.hi) = q11EdgeS001G030082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) = (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P03AtanShifted.lo) = q11EdgeS001G030082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P03AtanValue_exact : atanI q11EdgeS001G030082P03AtanArgument = q11EdgeS001G030082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P03AtanArgument q11EdgeS001G030082P03AtanMagnitude q11EdgeS001G030082P03AtanPositive q11EdgeS001G030082P03AtanValue
    q11EdgeS001G030082P03AtanMagnitude_exact q11EdgeS001G030082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03AtanArgument = N3.frac (88956449519836285359) (6197379482500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6197379482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6197379482499999999 rfl
  have hInt7 : (0 : Int) * 6197379482500000000 ≤ (88956449519836285359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88956449519836285359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P03AtanPositive.lo = N3.frac (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_270a7e5675204b28
  have hBridge10 : q11EdgeS001G030082P03AtanPositive.hi = N3.frac (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863) (((859165191650390625 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b06fbbbe876512a6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650632093907 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) ≤ (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274737097344281713463980289521288427385844704059518555635773901904774942045437081532302117544216939038977101404142113499919488644152645642075766784 rfl
  have hInt13 : (1788114281838475250152536049532175468866782013415930758786912438708659379079549332376162115496066034342064267841224490371034070627145636384961246809 : Int) * 1099511627776 < ((1650632093907 : Int)+1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 916353547221988212127580712492158432176974853705523345271306297420649412604148701375523801826062061199412744422544973492688972155847354357924233215 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P03AtanPositive.lo) = N3.frac (1650632093907) 1099511627776 := root129_rdn_cert (1650632093907 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650632093909 : Int)-1) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) < (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274920601211357146186587464564384603465755807518941447668630987864773172663897325800541181959963098486154608940082357192028599247365871714265202687 rfl
  have hInt17 : (1788114281839558707678895234015687475436814606565850617139521432730070812434651224629011368575374348554409357786240394742212025927340587628029757863 : Int) * 1099511627776 ≤ (1650632093909 : Int) * ((859165191650390625 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 916170043354912779404973537449062256097063750246100453238449211460651181985688457107284737410315901752235236886604729800579861552634128285734797312 rfl
  have hBridge18 : (rup q11EdgeS001G030082P03AtanPositive.hi) = N3.frac (1650632093909) 1099511627776 := root129_rup_cert (1650632093909 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P03AtanValue.lo = N3.frac (1650632093907) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082P03AtanValue.hi = N3.frac (1650632093909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650632093907 : Int) * 1099511627776 = (1650632093907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P03AtanPositive.lo) = q11EdgeS001G030082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650632093909 : Int) * 1099511627776 = (1650632093909 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P03AtanPositive.hi) = q11EdgeS001G030082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P03 : EV := ⟨⟨((-623742446421 : Rat) / 1099511627776), ((-623742446415 : Rat) / 1099511627776)⟩, ⟨((1265800737025 : Rat) / 2199023255552), ((632900368515 : Rat) / 1099511627776)⟩, ⟨((1650632093907 : Rat) / 1099511627776), ((1650632093909 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082P03AtU_exact : edge q11EdgeS001G030082P03U q11EdgeS001G030082Y = q11EdgeS001G030082P03 := by
  refine q11Edge082_exact q11EdgeS001G030082P03U q11EdgeS001G030082Y q11EdgeS001G030082P03LogArgument q11EdgeS001G030082P03AtanArgument q11EdgeS001G030082P03LogValue q11EdgeS001G030082P03AtanValue q11EdgeS001G030082P03
    q11EdgeS001G030082P03LogArgument_exact q11EdgeS001G030082P03AtanArgument_exact q11EdgeS001G030082P03LogValue_exact q11EdgeS001G030082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P03U = N3.frac (88956449519836285359) (50146478947579611250) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (50146478947579611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50146478947579611249 rfl
  have hInt18 : (0 : Int) * 50146478947579611250 ≤ (88956449519836285359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88956449519836285359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P03LogValue.lo = N3.frac (1265800737025) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082P03LogValue.hi = N3.frac (632900368515) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1265800737025 : Int) * (2199023255552 : Int) = (1265800737025 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) = N3.frac (1265800737025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (632900368515 : Int) * (1099511627776 : Int) = (632900368515 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) = N3.frac (632900368515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P03AtanValue.lo = N3.frac (1650632093907) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082P03AtanValue.hi = N3.frac (1650632093909) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1265800737025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933222518527 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) - (1 : Rat)) = N3.frac (-933222518527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88956449519836285359 : Int) * (-933222518527 : Int) * (110273273389776347481673564160000 : Int) = (-83016161860121558067446236346193 : Int) * 50146478947579611250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) - (1 : Rat))) = N3.frac (-83016161860121558067446236346193) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1650632093907 : Int) * (344603979343051085880229888 : Int) = (63934959199595344144546875 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.lo) = N3.frac (63934959199595344144546875) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-83016161860121558067446236346193 : Int) * 344603979343051085880229888 + (63934959199595344144546875 : Int) * 110273273389776347481673564160000) * (110273273389776347481673564160000 : Int) = (-62556974916251047941191236346193 : Int) * 110273273389776347481673564160000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.lo)) = N3.frac (-62556974916251047941191236346193) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((632900368515 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466611259261 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) - (1 : Rat)) = N3.frac (-466611259261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50146478947579611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88956449519836285359 : Int) * (-466611259261 : Int) * (55136636694888173740836782080000 : Int) = (-41508080929838387909923527459699 : Int) * 50146478947579611250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) - (1 : Rat))) = N3.frac (-41508080929838387909923527459699) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1650632093909 : Int) * (344603979343051085880229888 : Int) = (63934959199672811388078125 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.hi) = N3.frac (63934959199672811388078125) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41508080929838387909923527459699 : Int) * 344603979343051085880229888 + (63934959199672811388078125 : Int) * 55136636694888173740836782080000) * (55136636694888173740836782080000 : Int) = (-31278487457890738087831027459699 : Int) * 55136636694888173740836782080000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.hi)) = N3.frac (-31278487457890738087831027459699) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110273273389776347481673564160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-623742446421 : Int) * 110273273389776347481673564160000 ≤ (-62556974916251047941191236346193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81267470975861576972305780703232 rfl
  have hInt80 : (-62556974916251047941191236346193 : Int) * 1099511627776 < ((-623742446421 : Int)+1) * 110273273389776347481673564160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29005802413914770509367783456767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.lo))) = N3.frac (-623742446421) 1099511627776 := root129_rdn_cert (-623742446421 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55136636694888173740836782080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-623742446415 : Int)-1) * 55136636694888173740836782080000 < (-31278487457890738087831027459699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23100360150810158084067296280575 rfl
  have hInt84 : (-31278487457890738087831027459699 : Int) * 1099511627776 ≤ (-623742446415 : Int) * 55136636694888173740836782080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32036276544078015656769485799424 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.hi))) = N3.frac (-623742446415) 1099511627776 := root129_rup_cert (-623742446415 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P03.g.lo = N3.frac (-623742446421) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-623742446421 : Int) * 1099511627776 = (-623742446421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.lo))) = q11EdgeS001G030082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P03.g.hi = N3.frac (-623742446415) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-623742446415 : Int) * 1099511627776 = (-623742446415 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P03AtanValue.hi))) = q11EdgeS001G030082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P03.l.lo = N3.frac (1265800737025) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1265800737025 : Int) * 2199023255552 = (1265800737025 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.lo) = q11EdgeS001G030082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P03.l.hi = N3.frac (632900368515) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (632900368515 : Int) * 1099511627776 = (632900368515 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P03LogValue.hi) = q11EdgeS001G030082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P03.a.lo = N3.frac (1650632093907) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1650632093907 : Int) * 1099511627776 = (1650632093907 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082P03AtanValue.lo = q11EdgeS001G030082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P03.a.hi = N3.frac (1650632093909) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1650632093909 : Int) * 1099511627776 = (1650632093909 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082P03AtanValue.hi = q11EdgeS001G030082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P03_exact : edge (q11EdgeS001G030082X - pinnedEdge 3) q11EdgeS001G030082Y = q11EdgeS001G030082P03 := by
  rw [q11EdgeS001G030082P03U_exact]
  exact q11EdgeS001G030082P03AtU_exact

end Li2Lean.P0.Q11Data
end
