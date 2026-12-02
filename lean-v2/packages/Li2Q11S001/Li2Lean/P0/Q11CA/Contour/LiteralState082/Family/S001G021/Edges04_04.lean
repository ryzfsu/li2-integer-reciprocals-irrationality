/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082P04U : Rat := ((13235152639113448691 : Rat) / 8017826439554045000)
def q11EdgeS001G021082P04LogArgument : Rat := ((175917134433954624881172361703489613481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082P04AtanArgument : Rat := ((13235152639113448691 : Rat) / 864794226000000000)
theorem q11EdgeS001G021082P04U_exact : q11EdgeS001G021082X - pinnedEdge 4 = q11EdgeS001G021082P04U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (24 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (13235152639113448691 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 4) = N3.frac (13235152639113448691) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P04U = N3.frac (13235152639113448691) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13235152639113448691 : Int) * 8017826439554045000 = (13235152639113448691 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 4) = q11EdgeS001G021082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P04LogArgument_exact : q11EdgeS001G021082P04U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P04LogArgument := by
  have hBridge1 : q11EdgeS001G021082P04U = N3.frac (13235152639113448691) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13235152639113448691 : Int) * (13235152639113448691 : Int) * (64285540814811894020098475862025000000 : Int) = (175169265380631685805172361703489613481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082P04U * q11EdgeS001G021082P04U) = N3.frac (175169265380631685805172361703489613481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04U ^ 2) = (q11EdgeS001G021082P04U * q11EdgeS001G021082P04U) := pow_two q11EdgeS001G021082P04U
  have hBridge8 : (q11EdgeS001G021082P04U ^ 2) = N3.frac (175169265380631685805172361703489613481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((175169265380631685805172361703489613481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (175917134433954624881172361703489613481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P04U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (175917134433954624881172361703489613481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P04LogArgument = N3.frac (175917134433954624881172361703489613481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175917134433954624881172361703489613481 : Int) * 64285540814811894020098475862025000000 = (175917134433954624881172361703489613481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P04U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P04AtanArgument_exact : q11EdgeS001G021082P04U / q11EdgeS001G021082Y = q11EdgeS001G021082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P04U = N3.frac (13235152639113448691) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13235152639113448691 : Int) * 1603565287910809 * (864794226000000000 : Int) = (13235152639113448691 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P04U / q11EdgeS001G021082Y) = N3.frac (13235152639113448691) (864794226000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P04AtanArgument = N3.frac (13235152639113448691) (864794226000000000) := rfl
  have hInt10 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13235152639113448691 : Int) * 864794226000000000 = (13235152639113448691 : Int) * 864794226000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P04U / q11EdgeS001G021082Y) = q11EdgeS001G021082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P04LogK : Int := 2
def q11EdgeS001G021082P04LogDown : Rat := ((376101165953 : Rat) / 549755813888)
def q11EdgeS001G021082P04LogUp : Rat := ((752202331907 : Rat) / 1099511627776)
def q11EdgeS001G021082P04LogY : Rat := ((-173654647935 : Rat) / 925856979841)
theorem q11EdgeS001G021082P04LogK_exact : logRed q11EdgeS001G021082P04LogArgument = q11EdgeS001G021082P04LogK := by
  have hBridge1 : q11EdgeS001G021082P04LogArgument = N3.frac (175917134433954624881172361703489613481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (24073229996177261029887109462747264921 : Int) * 175917134433954624881172361703489613481 + (-65876301012953000155471237885190893128 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P04LogArgument.num = (175917134433954624881172361703489613481 : Int) ∧ q11EdgeS001G021082P04LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (24073229996177261029887109462747264921) (-65876301012953000155471237885190893128) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 175917134433954624881172361703489613481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (175917134433954624881172361703489613481 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 175917134433954624881172361703489613481 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175917134433954624881172361703489613481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (175917134433954624881172361703489613481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P04LogArgument / pow2z (2 : Int)) = N3.frac (175917134433954624881172361703489613481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (257142163259247576080393903448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257142163259247576080393903448099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (175917134433954624881172361703489613481 : Int) * 3 ≤ (4 : Int) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 500817249735126429678058528681931159557 rfl
  have hBridge42 : (q11EdgeS001G021082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (257142163259247576080393903448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257142163259247576080393903448099999999 rfl
  have hInt45 : (2 : Int) * 257142163259247576080393903448100000000 ≤ (175917134433954624881172361703489613481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13467076783368722482729278214268840443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 175917134433954624881172361703489613481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G021082P04LogDown_exact : rdn (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK) = q11EdgeS001G021082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogArgument = N3.frac (175917134433954624881172361703489613481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175917134433954624881172361703489613481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (175917134433954624881172361703489613481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK) = N3.frac (175917134433954624881172361703489613481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (257142163259247576080393903448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752202331906 : Int) * 257142163259247576080393903448100000000 ≤ (175917134433954624881172361703489613481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207486021370852491139475132924783648256 rfl
  have hInt18 : (175917134433954624881172361703489613481 : Int) * 1099511627776 < ((752202331906 : Int)+1) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49656141888395084940918770523316351743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK)) = N3.frac (752202331906) 1099511627776 := root129_rdn_cert (752202331906 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P04LogDown = N3.frac (376101165953) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752202331906 : Int) * 549755813888 = (376101165953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK)) = q11EdgeS001G021082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P04LogUp_exact : rup (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK) = q11EdgeS001G021082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogArgument = N3.frac (175917134433954624881172361703489613481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175917134433954624881172361703489613481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (175917134433954624881172361703489613481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK) = N3.frac (175917134433954624881172361703489613481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (257142163259247576080393903448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752202331907 : Int)-1) * 257142163259247576080393903448100000000 < (175917134433954624881172361703489613481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207486021370852491139475132924783648255 rfl
  have hInt18 : (175917134433954624881172361703489613481 : Int) * 1099511627776 ≤ (752202331907 : Int) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49656141888395084940918770523316351744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK)) = N3.frac (752202331907) 1099511627776 := root129_rup_cert (752202331907 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P04LogUp = N3.frac (752202331907) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752202331907 : Int) * 1099511627776 = (752202331907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P04LogArgument / pow2z q11EdgeS001G021082P04LogK)) = q11EdgeS001G021082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P04LogY_exact : logCoordinate q11EdgeS001G021082P04LogDown = q11EdgeS001G021082P04LogY := by
  have hBridge1 : q11EdgeS001G021082P04LogDown = N3.frac (376101165953) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376101165953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173654647935 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P04LogDown - (1 : Rat)) = N3.frac (-173654647935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376101165953 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925856979841 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P04LogDown + (1 : Rat)) = N3.frac (925856979841) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173654647935 : Int) * 549755813888 * (925856979841 : Int) = (-173654647935 : Int) * 549755813888 * (925856979841 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P04LogDown - (1 : Rat)) / (q11EdgeS001G021082P04LogDown + (1 : Rat))) = N3.frac (-173654647935) (925856979841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P04LogDown = ((q11EdgeS001G021082P04LogDown - (1 : Rat)) / (q11EdgeS001G021082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P04LogDown = N3.frac (-173654647935) (925856979841) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt23 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173654647935 : Int) * 925856979841 = (-173654647935 : Int) * 925856979841 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P04LogDown = q11EdgeS001G021082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P04LogH0 : Rat := ((36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652 : Rat) / 35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877)
def q11EdgeS001G021082P04LogH1 : Rat := ((42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237 : Rat) / 124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351)
def q11EdgeS001G021082P04LogH2 : Rat := ((49754433238720076996177222916626684792396118436618419388380772566919464032 : Rat) / 242506933132559152257522146370423863160084542433924201724723453505800070785)
def q11EdgeS001G021082P04LogH3 : Rat := ((8310447276899671782821322164424226877676361410871 : Rat) / 56580443207541867234231582962745013887089111569997)
def q11EdgeS001G021082P04LogH4 : Rat := ((9700726049068135882116116 : Rat) / 84863903564909490158142819)
def q11EdgeS001G021082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P04LogP1 : Rat := ((30155936749428799764225 : Rat) / 857211147120297880385281)
def q11EdgeS001G021082P04LogP2 : Rat := ((909380521235550406137094295246849415589850625 : Rat) / 734810950747296977067942635879805375157001448961)
def q11EdgeS001G021082P04LogP3 : Rat := ((27423221479541851530768088609952411344883591541437125112302968890625 : Rat) / 629888138006647148720836743819282761454765045282920004479801177937143041)
def q11EdgeS001G021082P04LogP4 : Rat := ((826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625 : Rat) / 539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521)
def q11EdgeS001G021082P04LogP5 : Rat := ((24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625 : Rat) / 462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401)
def q11EdgeS001G021082P04LogP6 : Rat := ((752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625 : Rat) / 396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681)
theorem q11EdgeS001G021082P04LogH6_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 6 0 = q11EdgeS001G021082P04LogH6 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P04LogH5_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 5 1 = q11EdgeS001G021082P04LogH5 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30155936749428799764225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857211147120297880385281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH6)) = q11EdgeS001G021082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 5 0 q11EdgeS001G021082P04LogH6 q11EdgeS001G021082P04LogH5 q11EdgeS001G021082P04LogH6_exact hBridge32
theorem q11EdgeS001G021082P04LogH4_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 4 2 = q11EdgeS001G021082P04LogH4 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH4 = N3.frac (9700726049068135882116116) (84863903564909490158142819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9429322618323276684238091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30155936749428799764225 : Int) * (1 : Int) * (9429322618323276684238091 : Int) = (30155936749428799764225 : Int) * 857211147120297880385281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH5) = N3.frac (30155936749428799764225) (9429322618323276684238091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9429322618323276684238091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84863903564909490158142819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9429322618323276684238091 + (30155936749428799764225 : Int) * 9) * (84863903564909490158142819 : Int) = (9700726049068135882116116 : Int) * 9 * 9429322618323276684238091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH5)) = N3.frac (9700726049068135882116116) (84863903564909490158142819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84863903564909490158142819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84863903564909490158142819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9700726049068135882116116 : Int) * 84863903564909490158142819 = (9700726049068135882116116 : Int) * 84863903564909490158142819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH5)) = q11EdgeS001G021082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 4 1 q11EdgeS001G021082P04LogH5 q11EdgeS001G021082P04LogH4 q11EdgeS001G021082P04LogH5_exact hBridge32
theorem q11EdgeS001G021082P04LogH3_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 3 3 = q11EdgeS001G021082P04LogH3 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH3 = N3.frac (8310447276899671782821322164424226877676361410871) (56580443207541867234231582962745013887089111569997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P04LogH4 = N3.frac (9700726049068135882116116) (84863903564909490158142819) := rfl
  have hInt19 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84863903564909490158142819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8082920458220266747747368994677859126727015938571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30155936749428799764225 : Int) * (9700726049068135882116116 : Int) * (8082920458220266747747368994677859126727015938571 : Int) = (32503831239915005010564738535195392992763638900 : Int) * 857211147120297880385281 * 84863903564909490158142819 := rfl
  have hBridge23 : ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH4) = N3.frac (32503831239915005010564738535195392992763638900) (8082920458220266747747368994677859126727015938571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8082920458220266747747368994677859126727015938571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56580443207541867234231582962745013887089111569997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8082920458220266747747368994677859126727015938571 + (32503831239915005010564738535195392992763638900 : Int) * 7) * (56580443207541867234231582962745013887089111569997 : Int) = (8310447276899671782821322164424226877676361410871 : Int) * 7 * 8082920458220266747747368994677859126727015938571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH4)) = N3.frac (8310447276899671782821322164424226877676361410871) (56580443207541867234231582962745013887089111569997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56580443207541867234231582962745013887089111569997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56580443207541867234231582962745013887089111569997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8310447276899671782821322164424226877676361410871 : Int) * 56580443207541867234231582962745013887089111569997 = (8310447276899671782821322164424226877676361410871 : Int) * 56580443207541867234231582962745013887089111569997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH4)) = q11EdgeS001G021082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 3 2 q11EdgeS001G021082P04LogH4 q11EdgeS001G021082P04LogH3 q11EdgeS001G021082P04LogH4_exact hBridge32
theorem q11EdgeS001G021082P04LogH2_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 2 4 = q11EdgeS001G021082P04LogH2 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH2 = N3.frac (49754433238720076996177222916626684792396118436618419388380772566919464032) (242506933132559152257522146370423863160084542433924201724723453505800070785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P04LogH3 = N3.frac (8310447276899671782821322164424226877676361410871) (56580443207541867234231582962745013887089111569997) := rfl
  have hInt19 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56580443207541867234231582962745013887089111569997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48501386626511830451504429274084772632016908486784840344944690701160014157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30155936749428799764225 : Int) * (8310447276899671782821322164424226877676361410871 : Int) * (48501386626511830451504429274084772632016908486784840344944690701160014157 : Int) = (250609322441649308934558728508382432075841989966715808687216373151889975 : Int) * 857211147120297880385281 * 56580443207541867234231582962745013887089111569997 := rfl
  have hBridge23 : ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH3) = N3.frac (250609322441649308934558728508382432075841989966715808687216373151889975) (48501386626511830451504429274084772632016908486784840344944690701160014157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48501386626511830451504429274084772632016908486784840344944690701160014157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242506933132559152257522146370423863160084542433924201724723453505800070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48501386626511830451504429274084772632016908486784840344944690701160014157 + (250609322441649308934558728508382432075841989966715808687216373151889975 : Int) * 5) * (242506933132559152257522146370423863160084542433924201724723453505800070785 : Int) = (49754433238720076996177222916626684792396118436618419388380772566919464032 : Int) * 5 * 48501386626511830451504429274084772632016908486784840344944690701160014157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH3)) = N3.frac (49754433238720076996177222916626684792396118436618419388380772566919464032) (242506933132559152257522146370423863160084542433924201724723453505800070785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242506933132559152257522146370423863160084542433924201724723453505800070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242506933132559152257522146370423863160084542433924201724723453505800070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49754433238720076996177222916626684792396118436618419388380772566919464032 : Int) * 242506933132559152257522146370423863160084542433924201724723453505800070785 = (49754433238720076996177222916626684792396118436618419388380772566919464032 : Int) * 242506933132559152257522146370423863160084542433924201724723453505800070785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH3)) = q11EdgeS001G021082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 2 3 q11EdgeS001G021082P04LogH3 q11EdgeS001G021082P04LogH2 q11EdgeS001G021082P04LogH3_exact hBridge32
theorem q11EdgeS001G021082P04LogH1_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 1 5 = q11EdgeS001G021082P04LogH1 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH1 = N3.frac (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237) (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P04LogH2 = N3.frac (49754433238720076996177222916626684792396118436618419388380772566919464032) (242506933132559152257522146370423863160084542433924201724723453505800070785) := rfl
  have hInt19 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (242506933132559152257522146370423863160084542433924201724723453505800070785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41575929267037280797320027432703115523593838150413176833852244795833875047604106700890718574423117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30155936749428799764225 : Int) * (49754433238720076996177222916626684792396118436618419388380772566919464032 : Int) * (41575929267037280797320027432703115523593838150413176833852244795833875047604106700890718574423117 : Int) = (300078308350104109771008384245000449291604466599820133836558599379161514221438185235896993571040 : Int) * 857211147120297880385281 * 242506933132559152257522146370423863160084542433924201724723453505800070785 := rfl
  have hBridge23 : ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH2) = N3.frac (300078308350104109771008384245000449291604466599820133836558599379161514221438185235896993571040) (41575929267037280797320027432703115523593838150413176833852244795833875047604106700890718574423117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41575929267037280797320027432703115523593838150413176833852244795833875047604106700890718574423117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41575929267037280797320027432703115523593838150413176833852244795833875047604106700890718574423117 + (300078308350104109771008384245000449291604466599820133836558599379161514221438185235896993571040 : Int) * 3) * (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 : Int) = (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237 : Int) * 3 * 41575929267037280797320027432703115523593838150413176833852244795833875047604106700890718574423117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH2)) = N3.frac (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237) (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237 : Int) * 124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 = (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237 : Int) * 124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH2)) = q11EdgeS001G021082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 1 4 q11EdgeS001G021082P04LogH2 q11EdgeS001G021082P04LogH1 q11EdgeS001G021082P04LogH2_exact hBridge32
theorem q11EdgeS001G021082P04LogH0_exact : hsum (q11EdgeS001G021082P04LogY ^ 2) 0 6 = q11EdgeS001G021082P04LogH0 := by
  have hBridge1 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt2 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge6 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge8 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P04LogH0 = N3.frac (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652) (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P04LogH1 = N3.frac (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237) (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351) := rfl
  have hInt19 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30155936749428799764225 : Int) * (42476164192087593126633052585438116871468651550212637235361920593971359590268421256598409555136237 : Int) * (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) = (426969506911648637928381009547503584782135436689115612794755387716699825968302386098259509692659322430875306187784573775 : Int) * 857211147120297880385281 * 124727787801111842391960082298109346570781514451239530501556734387501625142812320102672155723269351 := rfl
  have hBridge23 : ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH1) = N3.frac (426969506911648637928381009547503584782135436689115612794755387716699825968302386098259509692659322430875306187784573775) (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 + (426969506911648637928381009547503584782135436689115612794755387716699825968302386098259509692659322430875306187784573775 : Int) * 1) * (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) = (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652 : Int) * 1 * 35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH1)) = N3.frac (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652) (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652 : Int) * 35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 = (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652 : Int) * 35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P04LogY ^ 2) * q11EdgeS001G021082P04LogH1)) = q11EdgeS001G021082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 0 5 q11EdgeS001G021082P04LogH1 q11EdgeS001G021082P04LogH0 q11EdgeS001G021082P04LogH1_exact hBridge32
theorem q11EdgeS001G021082P04LogP0_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P04LogP0 := by
  have hBridge1 : q11EdgeS001G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P04LogP1_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P04LogP1 := by
  have hBridge1 : q11EdgeS001G021082P04LogP1 = N3.frac (30155936749428799764225) (857211147120297880385281) := rfl
  have hBridge2 : q11EdgeS001G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt4 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge8 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge10 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30155936749428799764225 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 1 * 857211147120297880385281 := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogP0 * (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30155936749428799764225 : Int) * 857211147120297880385281 = (30155936749428799764225 : Int) * 857211147120297880385281 := rfl
  have hBridge19 : (q11EdgeS001G021082P04LogP0 * (q11EdgeS001G021082P04LogY ^ 2)) = q11EdgeS001G021082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 0 q11EdgeS001G021082P04LogP0 q11EdgeS001G021082P04LogP1 q11EdgeS001G021082P04LogP0_exact hBridge19
theorem q11EdgeS001G021082P04LogP2_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P04LogP2 := by
  have hBridge1 : q11EdgeS001G021082P04LogP2 = N3.frac (909380521235550406137094295246849415589850625) (734810950747296977067942635879805375157001448961) := rfl
  have hBridge2 : q11EdgeS001G021082P04LogP1 = N3.frac (30155936749428799764225) (857211147120297880385281) := rfl
  have hBridge3 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt4 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge8 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge10 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge9.trans hBridge8
  have hInt11 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734810950747296977067942635879805375157001448961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30155936749428799764225 : Int) * (30155936749428799764225 : Int) * (734810950747296977067942635879805375157001448961 : Int) = (909380521235550406137094295246849415589850625 : Int) * 857211147120297880385281 * 857211147120297880385281 := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogP1 * (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (909380521235550406137094295246849415589850625) (734810950747296977067942635879805375157001448961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734810950747296977067942635879805375157001448961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734810950747296977067942635879805375157001448961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (909380521235550406137094295246849415589850625 : Int) * 734810950747296977067942635879805375157001448961 = (909380521235550406137094295246849415589850625 : Int) * 734810950747296977067942635879805375157001448961 := rfl
  have hBridge19 : (q11EdgeS001G021082P04LogP1 * (q11EdgeS001G021082P04LogY ^ 2)) = q11EdgeS001G021082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 1 q11EdgeS001G021082P04LogP1 q11EdgeS001G021082P04LogP2 q11EdgeS001G021082P04LogP1_exact hBridge19
theorem q11EdgeS001G021082P04LogP3_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P04LogP3 := by
  have hBridge1 : q11EdgeS001G021082P04LogP3 = N3.frac (27423221479541851530768088609952411344883591541437125112302968890625) (629888138006647148720836743819282761454765045282920004479801177937143041) := rfl
  have hBridge2 : q11EdgeS001G021082P04LogP2 = N3.frac (909380521235550406137094295246849415589850625) (734810950747296977067942635879805375157001448961) := rfl
  have hBridge3 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt4 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge8 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge10 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge9.trans hBridge8
  have hInt11 : (734810950747296977067942635879805375157001448961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629888138006647148720836743819282761454765045282920004479801177937143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909380521235550406137094295246849415589850625 : Int) * (30155936749428799764225 : Int) * (629888138006647148720836743819282761454765045282920004479801177937143041 : Int) = (27423221479541851530768088609952411344883591541437125112302968890625 : Int) * 734810950747296977067942635879805375157001448961 * 857211147120297880385281 := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogP2 * (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (27423221479541851530768088609952411344883591541437125112302968890625) (629888138006647148720836743819282761454765045282920004479801177937143041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629888138006647148720836743819282761454765045282920004479801177937143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629888138006647148720836743819282761454765045282920004479801177937143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27423221479541851530768088609952411344883591541437125112302968890625 : Int) * 629888138006647148720836743819282761454765045282920004479801177937143041 = (27423221479541851530768088609952411344883591541437125112302968890625 : Int) * 629888138006647148720836743819282761454765045282920004479801177937143041 := rfl
  have hBridge19 : (q11EdgeS001G021082P04LogP2 * (q11EdgeS001G021082P04LogY ^ 2)) = q11EdgeS001G021082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 2 q11EdgeS001G021082P04LogP2 q11EdgeS001G021082P04LogP3 q11EdgeS001G021082P04LogP2_exact hBridge19
theorem q11EdgeS001G021082P04LogP4_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P04LogP4 := by
  have hBridge1 : q11EdgeS001G021082P04LogP4 = N3.frac (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625) (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521) := rfl
  have hBridge2 : q11EdgeS001G021082P04LogP3 = N3.frac (27423221479541851530768088609952411344883591541437125112302968890625) (629888138006647148720836743819282761454765045282920004479801177937143041) := rfl
  have hBridge3 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt4 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge8 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge10 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge9.trans hBridge8
  have hInt11 : (629888138006647148720836743819282761454765045282920004479801177937143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27423221479541851530768088609952411344883591541437125112302968890625 : Int) * (30155936749428799764225 : Int) * (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 : Int) = (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625 : Int) * 629888138006647148720836743819282761454765045282920004479801177937143041 * 857211147120297880385281 := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogP3 * (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625) (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625 : Int) * 539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 = (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625 : Int) * 539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 := rfl
  have hBridge19 : (q11EdgeS001G021082P04LogP3 * (q11EdgeS001G021082P04LogY ^ 2)) = q11EdgeS001G021082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 3 q11EdgeS001G021082P04LogP3 q11EdgeS001G021082P04LogP4 q11EdgeS001G021082P04LogP3_exact hBridge19
theorem q11EdgeS001G021082P04LogP5_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P04LogP5 := by
  have hBridge1 : q11EdgeS001G021082P04LogP5 = N3.frac (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625) (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401) := rfl
  have hBridge2 : q11EdgeS001G021082P04LogP4 = N3.frac (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625) (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521) := rfl
  have hBridge3 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt4 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge8 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge10 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge9.trans hBridge8
  have hInt11 : (539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826972932402641343164908809106765560145441113264685656660047295156419538785192509812890625 : Int) * (30155936749428799764225 : Int) * (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 : Int) = (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625 : Int) * 539947133338146503861299057567572928877842053901469829011068114231608766852001385725853487979521 * 857211147120297880385281 := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogP4 * (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625) (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625 : Int) * 462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 = (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625 : Int) * 462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 := rfl
  have hBridge19 : (q11EdgeS001G021082P04LogP4 * (q11EdgeS001G021082P04LogY ^ 2)) = q11EdgeS001G021082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 4 q11EdgeS001G021082P04LogP4 q11EdgeS001G021082P04LogP5 q11EdgeS001G021082P04LogP4_exact hBridge19
theorem q11EdgeS001G021082P04LogP6_exact : (q11EdgeS001G021082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P04LogP6 := by
  have hBridge1 : q11EdgeS001G021082P04LogP6 = N3.frac (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625) (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681) := rfl
  have hBridge2 : q11EdgeS001G021082P04LogP5 = N3.frac (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625) (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401) := rfl
  have hBridge3 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hInt4 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge8 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge10 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge9.trans hBridge8
  have hInt11 : (462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24938143443023710743448102994492887632356084057356720763684435557680089254054439306432365303484081623865712890625 : Int) * (30155936749428799764225 : Int) * (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 : Int) = (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625 : Int) * 462848701553108999089671813071098734195086552197802020782647987578810562557333384864626793746264290608971417417717830401 * 857211147120297880385281 := rfl
  have hBridge15 : (q11EdgeS001G021082P04LogP5 * (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625) (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625 : Int) * 396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 = (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625 : Int) * 396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 := rfl
  have hBridge19 : (q11EdgeS001G021082P04LogP5 * (q11EdgeS001G021082P04LogY ^ 2)) = q11EdgeS001G021082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04LogY ^ 2) 5 q11EdgeS001G021082P04LogP5 q11EdgeS001G021082P04LogP6 q11EdgeS001G021082P04LogP5_exact hBridge19
def q11EdgeS001G021082P04LogPositive : QI := ⟨((276713629879 : Rat) / 274877906944), ((1106854521139 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P04LogPositive_exact : logPos q11EdgeS001G021082P04LogArgument q11EdgeS001G021082P04LogK = q11EdgeS001G021082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P04LogArgument q11EdgeS001G021082P04LogK q11EdgeS001G021082P04LogDown q11EdgeS001G021082P04LogUp q11EdgeS001G021082P04LogY q11EdgeS001G021082P04LogH0 q11EdgeS001G021082P04LogP6 q11EdgeS001G021082P04LogPositive
    q11EdgeS001G021082P04LogDown_exact q11EdgeS001G021082P04LogUp_exact q11EdgeS001G021082P04LogY_exact q11EdgeS001G021082P04LogH0_exact q11EdgeS001G021082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04LogDown = N3.frac (376101165953) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082P04LogUp = N3.frac (752202331907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P04LogY = N3.frac (-173654647935) (925856979841) := rfl
  have hBridge7 : q11EdgeS001G021082P04LogH0 = N3.frac (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652) (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877) := rfl
  have hBridge8 : q11EdgeS001G021082P04LogP6 = N3.frac (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625) (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376101165953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376101165952 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925856979841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925856979840 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173654647935 : Int) * 1 < (0 : Int) * 925856979841 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173654647934 rfl
  have hBridge16 : q11EdgeS001G021082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082P04LogY) = N3.frac (173654647935) (925856979841) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173654647935) (925856979841))
  have hInt18 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173654647935 : Int) * (36066319526501041567833110616022106117803799955919871213058650431285113142882973020674522628155009699321674447352057514652 : Int) * (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) = (-6263084019685754275872859244861229808064428516750433754574241315151052232433984030811337703216449127942215584469607240704764164043620 : Int) * 925856979841 * 35639350019589392929904729606474602533021664519230755600263895043568413316914670634576263118462350376890799141164272940877 := rfl
  have hBridge22 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0) = N3.frac (-6263084019685754275872859244861229808064428516750433754574241315151052232433984030811337703216449127942215584469607240704764164043620) (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6263084019685754275872859244861229808064428516750433754574241315151052232433984030811337703216449127942215584469607240704764164043620 : Int) * (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) = (-12526168039371508551745718489722459616128857033500867509148482630302104464867968061622675406432898255884431168939214481409528328087240 : Int) * 1 * 32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) = N3.frac (-12526168039371508551745718489722459616128857033500867509148482630302104464867968061622675406432898255884431168939214481409528328087240) (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367342150943009941540895637708828393770669510871473339398840348905932769753136495671775470703380004174347861660461660056848986586191632966972481319201678721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173654647935 : Int) * (752033076316005576515270556953840160799256503369170266804761658113354360631375692187549336638240925545690691570835727898686543212890625 : Int) * (367342150943009941540895637708828393770669510871473339398840348905932769753136495671775470703380004174347861660461660056848986586191632966972481319201678721 : Int) = (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * 925856979841 * 396759066401480964261598061318738975776095577979951651169333584806863809286643647000805470599258293650958845016175302166454326056555593294727681 := rfl
  have hBridge32 : ((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) = N3.frac (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375) (367342150943009941540895637708828393770669510871473339398840348905932769753136495671775470703380004174347861660461660056848986586191632966972481319201678721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925856979841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173654647935 : Int) * (-173654647935 : Int) * (857211147120297880385281 : Int) = (30155936749428799764225 : Int) * 925856979841 * 925856979841 := rfl
  have hBridge37 : (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) = N3.frac (30155936749428799764225) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082P04LogY ^ 2) = (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogY) := pow_two q11EdgeS001G021082P04LogY
  have hBridge39 : (q11EdgeS001G021082P04LogY ^ 2) = N3.frac (30155936749428799764225) (857211147120297880385281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857211147120297880385281 - (30155936749428799764225 : Int) * 1) * (857211147120297880385281 : Int) = (827055210370869080621056 : Int) * 1 * 857211147120297880385281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2)) = N3.frac (827055210370869080621056) (857211147120297880385281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (367342150943009941540895637708828393770669510871473339398840348905932769753136495671775470703380004174347861660461660056848986586191632966972481319201678721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857211147120297880385281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354419376074238954474986220763098058318393396759290452257020148017816190406473992798856470361108919499638018459229707007025293355557756837868777764076650496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827055210370869080621056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * 857211147120297880385281 * (354419376074238954474986220763098058318393396759290452257020148017816190406473992798856470361108919499638018459229707007025293355557756837868777764076650496 : Int) = (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * 367342150943009941540895637708828393770669510871473339398840348905932769753136495671775470703380004174347861660461660056848986586191632966972481319201678721 * (827055210370869080621056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))) = N3.frac (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375) (354419376074238954474986220763098058318393396759290452257020148017816190406473992798856470361108919499638018459229707007025293355557756837868777764076650496) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (354419376074238954474986220763098058318393396759290452257020148017816190406473992798856470361108919499638018459229707007025293355557756837868777764076650496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * (177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 : Int) = (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * 1 * 354419376074238954474986220763098058318393396759290452257020148017816190406473992798856470361108919499638018459229707007025293355557756837868777764076650496 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2)))) = N3.frac (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375) (177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G021082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G021082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G021082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752202331907 : Int) * 549755813888 - (376101165953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G021082P04LogUp - q11EdgeS001G021082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752202331906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376101165953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (752202331906 : Int) = (1 : Int) * 1099511627776 * (376101165953 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082P04LogUp - q11EdgeS001G021082P04LogDown) / q11EdgeS001G021082P04LogDown) = N3.frac (1) (752202331906) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12526168039371508551745718489722459616128857033500867509148482630302104464867968061622675406432898255884431168939214481409528328087240 : Int) * 177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 - (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * 32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557) * (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) = (-5179916281527370859814791032422848131804626014292103706170342393710701280282705152371576988921838236180782033151911361343577025074813333692029205262731884595 : Int) * 32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 * 177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) = N3.frac (-5179916281527370859814791032422848131804626014292103706170342393710701280282705152371576988921838236180782033151911361343577025074813333692029205262731884595) (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5179916281527370859814791032422848131804626014292103706170342393710701280282705152371576988921838236180782033151911361343577025074813333692029205262731884595 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096) * (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 : Int) = (6549965212641478378270309487239385283865307784680058291156762406645699324317542977136468470421010664395504931833552951951366307177897917284638354993314474517587818734718257 : Int) * 13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogK : Rat) * L2.lo)) = N3.frac (6549965212641478378270309487239385283865307784680058291156762406645699324317542977136468470421010664395504931833552951951366307177897917284638354993314474517587818734718257) (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12526168039371508551745718489722459616128857033500867509148482630302104464867968061622675406432898255884431168939214481409528328087240 : Int) * 177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 + (130594039103130935195256012719090479169858676302332404015050903121261387817338570141545810044356524383345464801140150441965869010556685238037109375 : Int) * 32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557) * (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) = (-5179916261415888837932627012353422173064692222133867555611152175392862199608451428501437187123783489349877278116709781967993857012069506066299678605017040845 : Int) * 32996940972633319525000231165312311940494326783597694644620726927633260265063022154034029919647308127814463372699310365490978373860557 * 177209688037119477237493110381549029159196698379645226128510074008908095203236996399428235180554459749819009229614853503512646677778878418934388882038325248 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) = N3.frac (-5179916261415888837932627012353422173064692222133867555611152175392862199608451428501437187123783489349877278116709781967993857012069506066299678605017040845) (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752202331906 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5179916261415888837932627012353422173064692222133867555611152175392862199608451428501437187123783489349877278116709781967993857012069506066299678605017040845 : Int) * 752202331906 + (1 : Int) * 13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096) * (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) = (-5179916261397748577792402687443368509417017809409314156365188787524748232955276207826838534767879536328953028994994824125877582162592698501656561346861025229 : Int) * 13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 * 752202331906 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogUp - q11EdgeS001G021082P04LogDown) / q11EdgeS001G021082P04LogDown)) = N3.frac (-5179916261397748577792402687443368509417017809409314156365188787524748232955276207826838534767879536328953028994994824125877582162592698501656561346861025229) (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5179916261397748577792402687443368509417017809409314156365188787524748232955276207826838534767879536328953028994994824125877582162592698501656561346861025229 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096) * (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 : Int) = (6549965222240030262945182189331172632556381270951701023917988058261041661044313137783913338897524144246913390721951086192075407106554172353376143910974618676197159348957903 : Int) * 13645145978858199747286969499379275245258145775232682411895275698685923330649248722755974108902693400736063710680343719770473794188973638257947943916951044096 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogUp - q11EdgeS001G021082P04LogDown) / q11EdgeS001G021082P04LogDown)) + ((q11EdgeS001G021082P04LogK : Rat) * L2.hi)) = N3.frac (6549965222240030262945182189331172632556381270951701023917988058261041661044313137783913338897524144246913390721951086192075407106554172353376143910974618676197159348957903) (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106854519516 : Int) * 6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 ≤ (6549965212641478378270309487239385283865307784680058291156762406645699324317542977136468470421010664395504931833552951951366307177897917284638354993314474517587818734718257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3560599389580377287506991868524677690197536689178678458355558565231385684908726480160406069040914337150993535565148657488880437728510007563085009391886918039299478815506432 rfl
  have hInt115 : (6549965212641478378270309487239385283865307784680058291156762406645699324317542977136468470421010664395504931833552951951366307177897917284638354993314474517587818734718257 : Int) * 1099511627776 < ((1106854519516 : Int)+1) * 6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2945913242245165041941216701659684361412525802826041472243308707472702206979533752171811199379635723472205789367113629541565516684414586485390229368561081960700521184493567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogK : Rat) * L2.lo))) = N3.frac (1106854519516) 1099511627776 := root129_rdn_cert (1106854519516 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106854521139 : Int)-1) * 6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 < (6549965222240030262945182189331172632556381270951701023917988058261041661044313137783913338897524144246913390721951086192075407106554172353376143910974618676197159348957903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3716517579812632125041318950054941830045265065339130371424178709139392130647755031133562147537009244959896595599143361158226858956955523515846076936604941279960336829513727 rfl
  have hInt119 : (6549965222240030262945182189331172632556381270951701023917988058261041661044313137783913338897524144246913390721951086192075407106554172353376143910974618676197159348957903 : Int) * 1099511627776 ≤ (1106854521139 : Int) * 6506512631825542329448208570184362051610062492004719930598867272704087891888260232332217268420550060623199324932262287030445954412924594048475238760448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2789995052012910204406889620129420221564797426665589559174688563564695761240505201198655120883540815663302729333118925872219095455969070532629161823843058720039663170486272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogUp - q11EdgeS001G021082P04LogDown) / q11EdgeS001G021082P04LogDown)) + ((q11EdgeS001G021082P04LogK : Rat) * L2.hi))) = N3.frac (1106854521139) 1099511627776 := root129_rup_cert (1106854521139 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082P04LogPositive.lo = N3.frac (276713629879) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G021082P04LogPositive.hi = N3.frac (1106854521139) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106854519516 : Int) * 274877906944 = (276713629879 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogK : Rat) * L2.lo))) = q11EdgeS001G021082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106854521139 : Int) * 1099511627776 = (1106854521139 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082P04LogY * q11EdgeS001G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P04LogY) * q11EdgeS001G021082P04LogP6) / ((1 : Rat) - (q11EdgeS001G021082P04LogY ^ 2))))) + ((q11EdgeS001G021082P04LogUp - q11EdgeS001G021082P04LogDown) / q11EdgeS001G021082P04LogDown)) + ((q11EdgeS001G021082P04LogK : Rat) * L2.hi))) = q11EdgeS001G021082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082P04LogValue : QI := ⟨((276713629879 : Rat) / 274877906944), ((1106854521139 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082P04LogValue_exact : logI q11EdgeS001G021082P04LogArgument = q11EdgeS001G021082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P04LogArgument q11EdgeS001G021082P04LogK q11EdgeS001G021082P04LogPositive q11EdgeS001G021082P04LogValue q11EdgeS001G021082P04LogK_exact q11EdgeS001G021082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04LogArgument = N3.frac (175917134433954624881172361703489613481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (175917134433954624881172361703489613481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175917134433954624881172361703489613480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P04LogPositive.lo = N3.frac (276713629879) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G021082P04LogPositive.hi = N3.frac (1106854521139) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G021082P04LogValue.lo = N3.frac (276713629879) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G021082P04LogValue.hi = N3.frac (1106854521139) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (276713629879 : Int) * 274877906944 = (276713629879 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G021082P04LogPositive.lo = q11EdgeS001G021082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1106854521139 : Int) * 1099511627776 = (1106854521139 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G021082P04LogPositive.hi = q11EdgeS001G021082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P04AtanMagnitude : Rat := ((13235152639113448691 : Rat) / 864794226000000000)
def q11EdgeS001G021082P04AtanReduced : Rat := ((864794226000000000 : Rat) / 13235152639113448691)
def q11EdgeS001G021082P04AtanRatio : Rat := ((864794226000000000 : Rat) / 13235152639113448691)
def q11EdgeS001G021082P04AtanDown : Rat := ((71842866723 : Rat) / 1099511627776)
def q11EdgeS001G021082P04AtanUp : Rat := ((17960716681 : Rat) / 274877906944)
def q11EdgeS001G021082P04AtanIndex : Nat := 0
theorem q11EdgeS001G021082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P04AtanArgument = q11EdgeS001G021082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P04AtanArgument = N3.frac (13235152639113448691) (864794226000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (0 : Int) * 864794226000000000 ≤ (13235152639113448691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13235152639113448691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P04AtanMagnitude = N3.frac (13235152639113448691) (864794226000000000) := rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13235152639113448691 : Int) * 864794226000000000 = (13235152639113448691 : Int) * 864794226000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P04AtanArgument = q11EdgeS001G021082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P04AtanMagnitude = q11EdgeS001G021082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P04AtanMagnitude = N3.frac (13235152639113448691) (864794226000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt5 : (1 : Int) * 864794226000000000 < (13235152639113448691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12370358413113448690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (864794226000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 864794226000000000 * (13235152639113448691 : Int) = (864794226000000000 : Int) * 1 * (13235152639113448691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P04AtanMagnitude) = N3.frac (864794226000000000) (13235152639113448691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P04AtanReduced = N3.frac (864794226000000000) (13235152639113448691) := rfl
  have hInt14 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (864794226000000000 : Int) * 13235152639113448691 = (864794226000000000 : Int) * 13235152639113448691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P04AtanMagnitude) = q11EdgeS001G021082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P04AtanIndex_exact : atIdx q11EdgeS001G021082P04AtanReduced = q11EdgeS001G021082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P04AtanReduced = N3.frac (864794226000000000) (13235152639113448691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (13235152639113448691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13235152639113448690 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (864794226000000000 : Int) * 8 < (1 : Int) * 13235152639113448691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6316798831113448690 rfl
  have hBridge13 : q11EdgeS001G021082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P04AtanIndex]
theorem q11EdgeS001G021082P04AtanRatio_exact : (q11EdgeS001G021082P04AtanReduced - (q11EdgeS001G021082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P04AtanReduced * ((q11EdgeS001G021082P04AtanIndex : Rat) / 4)) = q11EdgeS001G021082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P04AtanReduced = N3.frac (864794226000000000) (13235152639113448691) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((864794226000000000 : Int) * 1 - (0 : Int) * 13235152639113448691) * (13235152639113448691 : Int) = (864794226000000000 : Int) * 13235152639113448691 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P04AtanReduced - ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (864794226000000000) (13235152639113448691) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (864794226000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13235152639113448691 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P04AtanReduced * ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P04AtanReduced * ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864794226000000000 : Int) * 1 * (13235152639113448691 : Int) = (864794226000000000 : Int) * 13235152639113448691 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P04AtanReduced - ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P04AtanReduced * ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864794226000000000) (13235152639113448691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P04AtanRatio = N3.frac (864794226000000000) (13235152639113448691) := rfl
  have hInt35 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13235152639113448691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864794226000000000 : Int) * 13235152639113448691 = (864794226000000000 : Int) * 13235152639113448691 := rfl
  have hBridge38 : ((q11EdgeS001G021082P04AtanReduced - ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P04AtanReduced * ((q11EdgeS001G021082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P04AtanDown_exact : rdn q11EdgeS001G021082P04AtanRatio = q11EdgeS001G021082P04AtanDown := by
  have hBridge1 : q11EdgeS001G021082P04AtanRatio = N3.frac (864794226000000000) (13235152639113448691) := rfl
  have hInt2 : 0 < (13235152639113448691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71842866723 : Int) * 13235152639113448691 ≤ (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10156810191588190407 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 < ((71842866723 : Int)+1) * 13235152639113448691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078342447525258283 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P04AtanRatio) = N3.frac (71842866723) 1099511627776 := root129_rdn_cert (71842866723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71842866723 : Int) * 1099511627776 = (71842866723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P04AtanRatio) = q11EdgeS001G021082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P04AtanUp_exact : rup q11EdgeS001G021082P04AtanRatio = q11EdgeS001G021082P04AtanUp := by
  have hBridge1 : q11EdgeS001G021082P04AtanRatio = N3.frac (864794226000000000) (13235152639113448691) := rfl
  have hInt2 : 0 < (13235152639113448691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71842866724 : Int)-1) * 13235152639113448691 < (864794226000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10156810191588190406 rfl
  have hInt4 : (864794226000000000 : Int) * 1099511627776 ≤ (71842866724 : Int) * 13235152639113448691 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3078342447525258284 rfl
  have hBridge5 : (rup q11EdgeS001G021082P04AtanRatio) = N3.frac (71842866724) 1099511627776 := root129_rup_cert (71842866724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P04AtanUp = N3.frac (17960716681) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71842866724 : Int) * 274877906944 = (17960716681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P04AtanRatio) = q11EdgeS001G021082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P04AtanH0 : Rat := ((992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G021082P04AtanH1 : Rat := ((820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G021082P04AtanH2 : Rat := ((135633710369294750109939977379506742015753831253279036397743875951119563157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G021082P04AtanH3 : Rat := ((16023319991249001304722497535152858793464393597111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G021082P04AtanH4 : Rat := ((13251731438270112254939375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P04AtanP1 : Rat := ((5161397498978740758729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082P04AtanP2 : Rat := ((26640024142464000211546897992881418589695441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082P04AtanP3 : Rat := ((137499753981646963688703723164737203167863864630810979065372254489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082P04AtanP4 : Rat := ((709690886311064789839220235587460236834872288196486982277884817879169644171389136184481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082P04AtanP5 : Rat := ((3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082P04AtanP6 : Rat := ((18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082P04AtanH6_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 6 0 = q11EdgeS001G021082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P04AtanH5_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 5 1 = q11EdgeS001G021082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5161397498978740758729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH6)) = q11EdgeS001G021082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P04AtanDown ^ 2) 5 0 q11EdgeS001G021082P04AtanH6 q11EdgeS001G021082P04AtanH5 q11EdgeS001G021082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c1465790a07a4b0 : q11EdgeS001G021082P04AtanH4 = N3.frac (13251731438270112254939375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanH4_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 4 2 = q11EdgeS001G021082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH4 = N3.frac (13251731438270112254939375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c1465790a07a4b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5161397498978740758729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5161397498978740758729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH5) = N3.frac (-5161397498978740758729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5161397498978740758729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251731438270112254939375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH5)) = N3.frac (13251731438270112254939375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251731438270112254939375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251731438270112254939375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH5)) = q11EdgeS001G021082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P04AtanDown ^ 2) 4 1 q11EdgeS001G021082P04AtanH5 q11EdgeS001G021082P04AtanH4 q11EdgeS001G021082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9397eaa7068d001e : q11EdgeS001G021082P04AtanH3 = N3.frac (16023319991249001304722497535152858793464393597111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanH3_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 3 3 = q11EdgeS001G021082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH3 = N3.frac (16023319991249001304722497535152858793464393597111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9397eaa7068d001e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P04AtanH4 = N3.frac (13251731438270112254939375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c1465790a07a4b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5161397498978740758729 : Int) * (13251731438270112254939375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7599717055847256502576517818036346107266339375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH4) = N3.frac (-7599717055847256502576517818036346107266339375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7599717055847256502576517818036346107266339375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16023319991249001304722497535152858793464393597111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH4)) = N3.frac (16023319991249001304722497535152858793464393597111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16023319991249001304722497535152858793464393597111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16023319991249001304722497535152858793464393597111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH4)) = q11EdgeS001G021082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P04AtanDown ^ 2) 3 2 q11EdgeS001G021082P04AtanH4 q11EdgeS001G021082P04AtanH3 q11EdgeS001G021082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6f30bfd07f544e9 : q11EdgeS001G021082P04AtanH2 = N3.frac (135633710369294750109939977379506742015753831253279036397743875951119563157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanH2_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 2 4 = q11EdgeS001G021082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH2 = N3.frac (135633710369294750109939977379506742015753831253279036397743875951119563157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6f30bfd07f544e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P04AtanH3 = N3.frac (16023319991249001304722497535152858793464393597111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9397eaa7068d001e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5161397498978740758729 : Int) * (16023319991249001304722497535152858793464393597111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-82702723728168653594786035539596740592485761228724675523960309682431919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH3) = N3.frac (-82702723728168653594786035539596740592485761228724675523960309682431919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-82702723728168653594786035539596740592485761228724675523960309682431919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135633710369294750109939977379506742015753831253279036397743875951119563157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH3)) = N3.frac (135633710369294750109939977379506742015753831253279036397743875951119563157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135633710369294750109939977379506742015753831253279036397743875951119563157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135633710369294750109939977379506742015753831253279036397743875951119563157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH3)) = q11EdgeS001G021082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P04AtanDown ^ 2) 2 3 q11EdgeS001G021082P04AtanH3 q11EdgeS001G021082P04AtanH2 q11EdgeS001G021082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64e6a87478c7c51d : q11EdgeS001G021082P04AtanH1 = N3.frac (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanH1_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 1 5 = q11EdgeS001G021082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH1 = N3.frac (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64e6a87478c7c51d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P04AtanH2 = N3.frac (135633710369294750109939977379506742015753831253279036397743875951119563157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6f30bfd07f544e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5161397498978740758729 : Int) * (135633710369294750109939977379506742015753831253279036397743875951119563157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-700059493477284819838052402684001804339310827070858390430889131232008731749604798947277214547453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH2) = N3.frac (-700059493477284819838052402684001804339310827070858390430889131232008731749604798947277214547453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-700059493477284819838052402684001804339310827070858390430889131232008731749604798947277214547453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH2)) = N3.frac (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH2)) = q11EdgeS001G021082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P04AtanDown ^ 2) 1 4 q11EdgeS001G021082P04AtanH2 q11EdgeS001G021082P04AtanH1 q11EdgeS001G021082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c8444dd619e3072c : q11EdgeS001G021082P04AtanH0 = N3.frac (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanH0_exact : hsum (-q11EdgeS001G021082P04AtanDown ^ 2) 0 6 = q11EdgeS001G021082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge8 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (-5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P04AtanH0 = N3.frac (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8444dd619e3072c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P04AtanH1 = N3.frac (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64e6a87478c7c51d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5161397498978740758729 : Int) * (820254830349118527262569199667225558709023308626098741258318351617858568230297797361998571826939401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1411220409963057222708497633181199493735523884270559422484962508106112608608936279611688569967612763393577257005548260443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH1) = N3.frac (-1411220409963057222708497633181199493735523884270559422484962508106112608608936279611688569967612763393577257005548260443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1411220409963057222708497633181199493735523884270559422484962508106112608608936279611688569967612763393577257005548260443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH1)) = N3.frac (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P04AtanDown ^ 2)) * q11EdgeS001G021082P04AtanH1)) = q11EdgeS001G021082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P04AtanDown ^ 2) 0 5 q11EdgeS001G021082P04AtanH1 q11EdgeS001G021082P04AtanH0 q11EdgeS001G021082P04AtanH1_exact hBridge33
theorem q11EdgeS001G021082P04AtanP0_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c96961567b509b1 : q11EdgeS001G021082P04AtanP1 = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanP1_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP1 = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c96961567b509b1
  have hBridge2 : q11EdgeS001G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge10 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5161397498978740758729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04AtanP0 * (q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5161397498978740758729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5161397498978740758729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P04AtanP0 * (q11EdgeS001G021082P04AtanDown ^ 2)) = q11EdgeS001G021082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04AtanDown ^ 2) 0 q11EdgeS001G021082P04AtanP0 q11EdgeS001G021082P04AtanP1 q11EdgeS001G021082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0c8033bb447ab024 : q11EdgeS001G021082P04AtanP2 = N3.frac (26640024142464000211546897992881418589695441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanP2_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP2 = N3.frac (26640024142464000211546897992881418589695441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c8033bb447ab024
  have hBridge2 : q11EdgeS001G021082P04AtanP1 = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c96961567b509b1
  have hBridge3 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge10 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5161397498978740758729 : Int) * (5161397498978740758729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26640024142464000211546897992881418589695441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04AtanP1 * (q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (26640024142464000211546897992881418589695441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26640024142464000211546897992881418589695441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26640024142464000211546897992881418589695441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P04AtanP1 * (q11EdgeS001G021082P04AtanDown ^ 2)) = q11EdgeS001G021082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04AtanDown ^ 2) 1 q11EdgeS001G021082P04AtanP1 q11EdgeS001G021082P04AtanP2 q11EdgeS001G021082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21cd68963345191c : q11EdgeS001G021082P04AtanP3 = N3.frac (137499753981646963688703723164737203167863864630810979065372254489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanP3_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP3 = N3.frac (137499753981646963688703723164737203167863864630810979065372254489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21cd68963345191c
  have hBridge2 : q11EdgeS001G021082P04AtanP2 = N3.frac (26640024142464000211546897992881418589695441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c8033bb447ab024
  have hBridge3 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge10 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26640024142464000211546897992881418589695441 : Int) * (5161397498978740758729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (137499753981646963688703723164737203167863864630810979065372254489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04AtanP2 * (q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (137499753981646963688703723164737203167863864630810979065372254489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137499753981646963688703723164737203167863864630810979065372254489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (137499753981646963688703723164737203167863864630810979065372254489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P04AtanP2 * (q11EdgeS001G021082P04AtanDown ^ 2)) = q11EdgeS001G021082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04AtanDown ^ 2) 2 q11EdgeS001G021082P04AtanP2 q11EdgeS001G021082P04AtanP3 q11EdgeS001G021082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_db769c3b76fa5757 : q11EdgeS001G021082P04AtanP4 = N3.frac (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanP4_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP4 = N3.frac (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db769c3b76fa5757
  have hBridge2 : q11EdgeS001G021082P04AtanP3 = N3.frac (137499753981646963688703723164737203167863864630810979065372254489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21cd68963345191c
  have hBridge3 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge10 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137499753981646963688703723164737203167863864630810979065372254489 : Int) * (5161397498978740758729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04AtanP3 * (q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P04AtanP3 * (q11EdgeS001G021082P04AtanDown ^ 2)) = q11EdgeS001G021082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04AtanDown ^ 2) 3 q11EdgeS001G021082P04AtanP3 q11EdgeS001G021082P04AtanP4 q11EdgeS001G021082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2c7b828a9e39932 : q11EdgeS001G021082P04AtanP5 = N3.frac (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanP5_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP5 = N3.frac (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2c7b828a9e39932
  have hBridge2 : q11EdgeS001G021082P04AtanP4 = N3.frac (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db769c3b76fa5757
  have hBridge3 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge10 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (709690886311064789839220235587460236834872288196486982277884817879169644171389136184481 : Int) * (5161397498978740758729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04AtanP4 * (q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P04AtanP4 * (q11EdgeS001G021082P04AtanDown ^ 2)) = q11EdgeS001G021082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04AtanDown ^ 2) 4 q11EdgeS001G021082P04AtanP4 q11EdgeS001G021082P04AtanP5 q11EdgeS001G021082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e47546bb951854df : q11EdgeS001G021082P04AtanP6 = N3.frac (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanP6_exact : (q11EdgeS001G021082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P04AtanP6 = N3.frac (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e47546bb951854df
  have hBridge2 : q11EdgeS001G021082P04AtanP5 = N3.frac (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2c7b828a9e39932
  have hBridge3 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71842866723 : Int) * (71842866723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161397498978740758729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P04AtanDown ^ 2) = (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanDown) := pow_two q11EdgeS001G021082P04AtanDown
  have hBridge10 : (q11EdgeS001G021082P04AtanDown ^ 2) = N3.frac (5161397498978740758729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3662996765653935652523195178547203169874598226684763779553891059800760431112086652867771855491644842055084649 : Int) * (5161397498978740758729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P04AtanP5 * (q11EdgeS001G021082P04AtanDown ^ 2)) = N3.frac (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P04AtanP5 * (q11EdgeS001G021082P04AtanDown ^ 2)) = q11EdgeS001G021082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P04AtanDown ^ 2) 5 q11EdgeS001G021082P04AtanP5 q11EdgeS001G021082P04AtanP6 q11EdgeS001G021082P04AtanP5_exact hBridge19
def q11EdgeS001G021082P04AtanSeries : QI := ⟨((1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Rat) / (5005 * 2 ^ 520)), ((1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G021082P04AtanShifted : QI := ⟨((1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Rat) / (5005 * 2 ^ 520)), ((1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G021082P04AtanPositive : QI := ⟨((493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G021082P04AtanValue : QI := ⟨((1655367940511 : Rat) / 1099511627776), ((1655367940513 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_49f454a3c4ddbf88 : q11EdgeS001G021082P04AtanSeries.lo = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ce19a1b96b2425d : q11EdgeS001G021082P04AtanSeries.hi = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanSeries_exact : atser q11EdgeS001G021082P04AtanRatio = q11EdgeS001G021082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P04AtanRatio q11EdgeS001G021082P04AtanDown q11EdgeS001G021082P04AtanUp q11EdgeS001G021082P04AtanH0 q11EdgeS001G021082P04AtanP6 q11EdgeS001G021082P04AtanSeries
    q11EdgeS001G021082P04AtanDown_exact q11EdgeS001G021082P04AtanUp_exact q11EdgeS001G021082P04AtanH0_exact q11EdgeS001G021082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04AtanDown = N3.frac (71842866723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P04AtanUp = N3.frac (17960716681) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G021082P04AtanH0 = N3.frac (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8444dd619e3072c
  have hBridge7 : q11EdgeS001G021082P04AtanP6 = N3.frac (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e47546bb951854df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71842866723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71842866723 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (71842866723 : Int) * (992754982653496749794820383587978372123201206354980493017318889760043221867874923652801772442885452339429143952502236689317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (71322363907369343885422958413834866733453642804273684187108073127821114639373257255222038063152393681977176546881599632830001988898191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanH0) = N3.frac (71322363907369343885422958413834866733453642804273684187108073127821114639373257255222038063152393681977176546881599632830001988898191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71842866723 : Int) * (18906182345013440044424222969914693468211064515389954750679960508124926300652931583588717007639590317243283703560001118974580651121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) = N3.frac (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) / (13 : Rat)) = N3.frac (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((71322363907369343885422958413834866733453642804273684187108073127821114639373257255222038063152393681977176546881599632830001988898191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanH0) - ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) / (13 : Rat))) = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((71322363907369343885422958413834866733453642804273684187108073127821114639373257255222038063152393681977176546881599632830001988898191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1358274338453536176755320650100416561516086145213115101526101096412122438852005991639001530026414459980030519881739001024221664143300563546483 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1120904814166401811098168664713764320009035712511548687749563394124161817977979523304413338791329448153522663930865699921825595500963945128342025426890203454963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanH0) + ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) / (13 : Rat))) = N3.frac (1120904814166401811098168664713764320009035712511548687749563394124161817977979523304413338791329448153522663930865699921825595500963945128342025426890203454963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17960716681 : Int) * 1099511627776 - (71842866723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082P04AtanUp - q11EdgeS001G021082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1120904814166401811098168664713764320009035712511548687749563394124161817977979523304413338791329448153522663930865699921825595500963945128342025426890203454963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanH0) + ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P04AtanUp - q11EdgeS001G021082P04AtanDown)) = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P04AtanSeries.lo = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f454a3c4ddbf88
  have hBridge52 : q11EdgeS001G021082P04AtanSeries.hi = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ce19a1b96b2425d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanH0) - ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) / (13 : Rat))) = q11EdgeS001G021082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanH0) + ((q11EdgeS001G021082P04AtanDown * q11EdgeS001G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P04AtanUp - q11EdgeS001G021082P04AtanDown)) = q11EdgeS001G021082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34e669509b20b9d6 : q11EdgeS001G021082P04AtanShifted.lo = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_430da74479c4809d : q11EdgeS001G021082P04AtanShifted.hi = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanShifted_exact : atanS q11EdgeS001G021082P04AtanReduced = q11EdgeS001G021082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P04AtanReduced q11EdgeS001G021082P04AtanRatio q11EdgeS001G021082P04AtanIndex q11EdgeS001G021082P04AtanSeries q11EdgeS001G021082P04AtanShifted
    q11EdgeS001G021082P04AtanIndex_exact q11EdgeS001G021082P04AtanRatio_exact q11EdgeS001G021082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04AtanSeries.lo = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49f454a3c4ddbf88
  have hBridge5 : q11EdgeS001G021082P04AtanSeries.hi = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ce19a1b96b2425d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P04AtanSeries.lo) = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P04AtanSeries.hi) = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P04AtanShifted.lo = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34e669509b20b9d6
  have hBridge17 : q11EdgeS001G021082P04AtanShifted.hi = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_430da74479c4809d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P04AtanSeries.lo) = q11EdgeS001G021082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P04AtanSeries.hi) = q11EdgeS001G021082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ec9ef7b3ee24ff63 : q11EdgeS001G021082P04AtanPositive.lo = N3.frac (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ba31a2c9c568188 : q11EdgeS001G021082P04AtanPositive.hi = N3.frac (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P04AtanPositive_exact : atanP q11EdgeS001G021082P04AtanMagnitude = q11EdgeS001G021082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P04AtanMagnitude q11EdgeS001G021082P04AtanReduced q11EdgeS001G021082P04AtanShifted q11EdgeS001G021082P04AtanPositive
    q11EdgeS001G021082P04AtanReduced_exact q11EdgeS001G021082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04AtanMagnitude = N3.frac (13235152639113448691) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (1 : Int) * 864794226000000000 < (13235152639113448691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12370358413113448690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P04AtanShifted.lo = N3.frac (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34e669509b20b9d6
  have hBridge24 : q11EdgeS001G021082P04AtanShifted.hi = N3.frac (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_430da74479c4809d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1120904814182026162592500205831829214144150509871820421453601574734211898560904508857206265720031580199355441246520633712088235648555662246616863294848185785843 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P04AtanShifted.hi) = N3.frac (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1120904814166400765226928055490908218412135135190796320363231580025533642880135285970135422746715886122344543591731515298325286561933156477660635085456272663053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P04AtanShifted.lo) = N3.frac (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P04AtanPositive.lo = N3.frac (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec9ef7b3ee24ff63
  have hBridge46 : q11EdgeS001G021082P04AtanPositive.hi = N3.frac (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ba31a2c9c568188
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P04AtanShifted.hi) = q11EdgeS001G021082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P04AtanShifted.lo) = q11EdgeS001G021082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P04AtanValue_exact : atanI q11EdgeS001G021082P04AtanArgument = q11EdgeS001G021082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P04AtanArgument q11EdgeS001G021082P04AtanMagnitude q11EdgeS001G021082P04AtanPositive q11EdgeS001G021082P04AtanValue
    q11EdgeS001G021082P04AtanMagnitude_exact q11EdgeS001G021082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04AtanArgument = N3.frac (13235152639113448691) (864794226000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (864794226000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864794225999999999 rfl
  have hInt7 : (0 : Int) * 864794226000000000 ≤ (13235152639113448691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13235152639113448691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P04AtanPositive.lo = N3.frac (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec9ef7b3ee24ff63
  have hBridge10 : q11EdgeS001G021082P04AtanPositive.hi = N3.frac (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ba31a2c9c568188
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1655367940511 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138850625575355382768501268275685705852245573164751945553567707554596886989124183484809769288948907562223359770687251072598360818593422914229697365279143928901416527748661248 rfl
  have hInt13 : (493317614650691784382080191859858656133937867131060397742705828851324197903984147434536318271792277384717172884955008527616312191141000231671737413213195301965928463258843673 : Int) * 1099511627776 < ((1655367940511 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188815774275048418419819020376756969284640295644158839873709758391826106030983739459005566952874098568580397310481512035424286561649704930408488246417393671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P04AtanPositive.lo) = N3.frac (1655367940511) 1099511627776 := root129_rdn_cert (1655367940511 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1655367940513 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138872560886360327232908291714457719623417397145984037727317874076081798403459952673607720972785372532780594488944782611323092029463803816038123241914556607319828135344603135 rfl
  have hInt17 : (493317614650989815186742284661206488809694825299653423593411048194542455133137159651488259801172672614613611963449377434265260272785218867328966208917815045856592230672795111 : Int) * 1099511627776 ≤ (1655367940513 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188793838964043473955411996937984955513468471662926747699959591870341194616647970270207615269037633598023162592223980496699555350779324028600062369781980992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G021082P04AtanPositive.hi) = N3.frac (1655367940513) 1099511627776 := root129_rup_cert (1655367940513 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P04AtanValue.lo = N3.frac (1655367940511) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082P04AtanValue.hi = N3.frac (1655367940513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655367940511 : Int) * 1099511627776 = (1655367940511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P04AtanPositive.lo) = q11EdgeS001G021082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655367940513 : Int) * 1099511627776 = (1655367940513 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P04AtanPositive.hi) = q11EdgeS001G021082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P04 : EV := ⟨⟨((-361441930141 : Rat) / 549755813888), ((-722883858941 : Rat) / 1099511627776)⟩, ⟨((276713629879 : Rat) / 549755813888), ((1106854521139 : Rat) / 2199023255552)⟩, ⟨((1655367940511 : Rat) / 1099511627776), ((1655367940513 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082P04AtU_exact : edge q11EdgeS001G021082P04U q11EdgeS001G021082Y = q11EdgeS001G021082P04 := by
  refine q11Edge082_exact q11EdgeS001G021082P04U q11EdgeS001G021082Y q11EdgeS001G021082P04LogArgument q11EdgeS001G021082P04AtanArgument q11EdgeS001G021082P04LogValue q11EdgeS001G021082P04AtanValue q11EdgeS001G021082P04
    q11EdgeS001G021082P04LogArgument_exact q11EdgeS001G021082P04AtanArgument_exact q11EdgeS001G021082P04LogValue_exact q11EdgeS001G021082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P04U = N3.frac (13235152639113448691) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (13235152639113448691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13235152639113448691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P04LogValue.lo = N3.frac (276713629879) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G021082P04LogValue.hi = N3.frac (1106854521139) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (276713629879 : Int) * (549755813888 : Int) = (276713629879 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) = N3.frac (276713629879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1106854521139 : Int) * (2199023255552 : Int) = (1106854521139 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) = N3.frac (1106854521139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P04AtanValue.lo = N3.frac (1655367940511) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082P04AtanValue.hi = N3.frac (1655367940513) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((276713629879 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273042184009 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) - (1 : Rat)) = N3.frac (-273042184009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13235152639113448691 : Int) * (-273042184009 : Int) * (4407846699889759244737576960000 : Int) = (-3613754982276016228114602182219 : Int) * 8017826439554045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) - (1 : Rat))) = N3.frac (-3613754982276016228114602182219) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1655367940511 : Int) * (13774520937155497639804928 : Int) = (2236800995092850452321875 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.lo) = N3.frac (2236800995092850452321875) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4407846699889759244737576960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3613754982276016228114602182219 : Int) * 13774520937155497639804928 + (2236800995092850452321875 : Int) * 4407846699889759244737576960000) * (4407846699889759244737576960000 : Int) = (-2897978663846304083371602182219 : Int) * 4407846699889759244737576960000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.lo)) = N3.frac (-2897978663846304083371602182219) (4407846699889759244737576960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1106854521139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092168734413 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1092168734413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13235152639113448691 : Int) * (-1092168734413 : Int) * (17631386799559036978950307840000 : Int) = (-14455019907623412179177281503383 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) - (1 : Rat))) = N3.frac (-14455019907623412179177281503383) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1655367940513 : Int) * (13774520937155497639804928 : Int) = (2236800995095552934278125 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.hi) = N3.frac (2236800995095552934278125) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-14455019907623412179177281503383 : Int) * 13774520937155497639804928 + (2236800995095552934278125 : Int) * 17631386799559036978950307840000) * (17631386799559036978950307840000 : Int) = (-11591914633901104423301281503383 : Int) * 17631386799559036978950307840000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.hi)) = N3.frac (-11591914633901104423301281503383) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4407846699889759244737576960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-722883860282 : Int) * 4407846699889759244737576960000 ≤ (-2897978663846304083371602182219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1816182886110497243135849005056 rfl
  have hInt80 : (-2897978663846304083371602182219 : Int) * 1099511627776 < ((-722883860282 : Int)+1) * 4407846699889759244737576960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2591663813779262001601727954943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.lo))) = N3.frac (-722883860282) 1099511627776 := root129_rdn_cert (-722883860282 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17631386799559036978950307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-722883858941 : Int)-1) * 17631386799559036978950307840000 < (-11591914633901104423301281503383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3237277824730386386593924513791 rfl
  have hInt84 : (-11591914633901104423301281503383 : Int) * 1099511627776 ≤ (-722883858941 : Int) * 17631386799559036978950307840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14394108974828650592356383326208 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.hi))) = N3.frac (-722883858941) 1099511627776 := root129_rup_cert (-722883858941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P04.g.lo = N3.frac (-361441930141) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-722883860282 : Int) * 549755813888 = (-361441930141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.lo))) = q11EdgeS001G021082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P04.g.hi = N3.frac (-722883858941) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-722883858941 : Int) * 1099511627776 = (-722883858941 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P04AtanValue.hi))) = q11EdgeS001G021082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P04.l.lo = N3.frac (276713629879) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (276713629879 : Int) * 549755813888 = (276713629879 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.lo) = q11EdgeS001G021082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P04.l.hi = N3.frac (1106854521139) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1106854521139 : Int) * 2199023255552 = (1106854521139 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P04LogValue.hi) = q11EdgeS001G021082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P04.a.lo = N3.frac (1655367940511) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655367940511 : Int) * 1099511627776 = (1655367940511 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082P04AtanValue.lo = q11EdgeS001G021082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P04.a.hi = N3.frac (1655367940513) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655367940513 : Int) * 1099511627776 = (1655367940513 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082P04AtanValue.hi = q11EdgeS001G021082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P04_exact : edge (q11EdgeS001G021082X - pinnedEdge 4) q11EdgeS001G021082Y = q11EdgeS001G021082P04 := by
  rw [q11EdgeS001G021082P04U_exact]
  exact q11EdgeS001G021082P04AtU_exact

end Li2Lean.P0.Q11Data
end
