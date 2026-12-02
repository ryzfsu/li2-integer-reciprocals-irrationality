/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P02U : Rat := ((148851872730015844109 : Rat) / 78256693740363205000)
def q11EdgeS001G013082P02LogArgument : Rat := ((22210834323345231639469339246175790003881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082P02AtanArgument : Rat := ((148851872730015844109 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082P02U_exact : q11EdgeS001G013082X - pinnedEdge 2 = q11EdgeS001G013082P02U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (16 : Int) * 78256693740363205000) * (78256693740363205000 : Int) = (148851872730015844109 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 2) = N3.frac (148851872730015844109) (78256693740363205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P02U = N3.frac (148851872730015844109) (78256693740363205000) := rfl
  have hInt9 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148851872730015844109 : Int) * 78256693740363205000 = (148851872730015844109 : Int) * 78256693740363205000 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 2) = q11EdgeS001G013082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P02LogArgument_exact : q11EdgeS001G013082P02U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P02LogArgument := by
  have hBridge1 : q11EdgeS001G013082P02U = N3.frac (148851872730015844109) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148851872730015844109 : Int) * (148851872730015844109 : Int) * (6124110115173001632499805317872025000000 : Int) = (22156880015232834503492776746175790003881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082P02U * q11EdgeS001G013082P02U) = N3.frac (22156880015232834503492776746175790003881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02U ^ 2) = (q11EdgeS001G013082P02U * q11EdgeS001G013082P02U) := pow_two q11EdgeS001G013082P02U
  have hBridge8 : (q11EdgeS001G013082P02U ^ 2) = N3.frac (22156880015232834503492776746175790003881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22156880015232834503492776746175790003881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (22210834323345231639469339246175790003881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P02U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (22210834323345231639469339246175790003881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P02LogArgument = N3.frac (22210834323345231639469339246175790003881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22210834323345231639469339246175790003881 : Int) * 6124110115173001632499805317872025000000 = (22210834323345231639469339246175790003881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P02U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P02AtanArgument_exact : q11EdgeS001G013082P02U / q11EdgeS001G013082Y = q11EdgeS001G013082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P02U = N3.frac (148851872730015844109) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148851872730015844109 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (148851872730015844109 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P02U / q11EdgeS001G013082Y) = N3.frac (148851872730015844109) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P02AtanArgument = N3.frac (148851872730015844109) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148851872730015844109 : Int) * 7345359631250000000 = (148851872730015844109 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P02U / q11EdgeS001G013082Y) = q11EdgeS001G013082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P02LogK : Int := 2
def q11EdgeS001G013082P02LogDown : Rat := ((996923232185 : Rat) / 1099511627776)
def q11EdgeS001G013082P02LogUp : Rat := ((498461616093 : Rat) / 549755813888)
def q11EdgeS001G013082P02LogY : Rat := ((-102588395591 : Rat) / 2096434859961)
theorem q11EdgeS001G013082P02LogK_exact : logRed q11EdgeS001G013082P02LogArgument = q11EdgeS001G013082P02LogK := by
  have hBridge1 : q11EdgeS001G013082P02LogArgument = N3.frac (22210834323345231639469339246175790003881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-334112230600973313200626481681254461479 : Int) * 22210834323345231639469339246175790003881 + (1211753423717120699533722444555498779759 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P02LogArgument.num = (22210834323345231639469339246175790003881 : Int) ∧ q11EdgeS001G013082P02LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-334112230600973313200626481681254461479) (1211753423717120699533722444555498779759) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22210834323345231639469339246175790003881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22210834323345231639469339246175790003881 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22210834323345231639469339246175790003881 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22210834323345231639469339246175790003881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (22210834323345231639469339246175790003881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P02LogArgument / pow2z (2 : Int)) = N3.frac (22210834323345231639469339246175790003881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24496440460692006529999221271488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496440460692006529999221271488099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22210834323345231639469339246175790003881 : Int) * 3 ≤ (4 : Int) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31353258872732331201588867347425029988357 rfl
  have hBridge42 : (q11EdgeS001G013082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24496440460692006529999221271488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496440460692006529999221271488099999999 rfl
  have hInt45 : (2 : Int) * 24496440460692006529999221271488100000000 ≤ (22210834323345231639469339246175790003881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17639622048651681858409575195551170011643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22210834323345231639469339246175790003881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G013082P02LogDown_exact : rdn (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK) = q11EdgeS001G013082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogArgument = N3.frac (22210834323345231639469339246175790003881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22210834323345231639469339246175790003881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (22210834323345231639469339246175790003881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK) = N3.frac (22210834323345231639469339246175790003881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24496440460692006529999221271488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996923232185 : Int) * 24496440460692006529999221271488100000000 ≤ (22210834323345231639469339246175790003881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23881565840760527900981613445449167398656 rfl
  have hInt18 : (22210834323345231639469339246175790003881 : Int) * 1099511627776 < ((996923232185 : Int)+1) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614874619931478629017607826038932601343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK)) = N3.frac (996923232185) 1099511627776 := root129_rdn_cert (996923232185 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P02LogDown = N3.frac (996923232185) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996923232185 : Int) * 1099511627776 = (996923232185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK)) = q11EdgeS001G013082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P02LogUp_exact : rup (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK) = q11EdgeS001G013082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogArgument = N3.frac (22210834323345231639469339246175790003881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22210834323345231639469339246175790003881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (22210834323345231639469339246175790003881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK) = N3.frac (22210834323345231639469339246175790003881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24496440460692006529999221271488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996923232186 : Int)-1) * 24496440460692006529999221271488100000000 < (22210834323345231639469339246175790003881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23881565840760527900981613445449167398655 rfl
  have hInt18 : (22210834323345231639469339246175790003881 : Int) * 1099511627776 ≤ (996923232186 : Int) * 24496440460692006529999221271488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614874619931478629017607826038932601344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK)) = N3.frac (996923232186) 1099511627776 := root129_rup_cert (996923232186 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P02LogUp = N3.frac (498461616093) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996923232186 : Int) * 549755813888 = (498461616093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P02LogArgument / pow2z q11EdgeS001G013082P02LogK)) = q11EdgeS001G013082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P02LogY_exact : logCoordinate q11EdgeS001G013082P02LogDown = q11EdgeS001G013082P02LogY := by
  have hBridge1 : q11EdgeS001G013082P02LogDown = N3.frac (996923232185) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((996923232185 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102588395591 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P02LogDown - (1 : Rat)) = N3.frac (-102588395591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((996923232185 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096434859961 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P02LogDown + (1 : Rat)) = N3.frac (2096434859961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102588395591 : Int) * 1099511627776 * (2096434859961 : Int) = (-102588395591 : Int) * 1099511627776 * (2096434859961 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P02LogDown - (1 : Rat)) / (q11EdgeS001G013082P02LogDown + (1 : Rat))) = N3.frac (-102588395591) (2096434859961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P02LogDown = ((q11EdgeS001G013082P02LogDown - (1 : Rat)) / (q11EdgeS001G013082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P02LogDown = N3.frac (-102588395591) (2096434859961) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt23 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102588395591 : Int) * 2096434859961 = (-102588395591 : Int) * 2096434859961 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P02LogDown = q11EdgeS001G013082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P02LogH0 : Rat := ((19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044 : Rat) / 19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345)
def q11EdgeS001G013082P02LogH1 : Rat := ((1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579 : Rat) / 4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945)
def q11EdgeS001G013082P02LogH2 : Rat := ((198430579790551692206232466391172212784926254158061252949298976598541966944 : Rat) / 990455631004346346718649119030869474224498516941907215203028042728652210545)
def q11EdgeS001G013082P02LogH3 : Rat := ((6450805175058125713598357373290505595593370230007 : Rat) / 45071527397015649064007851995391907375580775558029)
def q11EdgeS001G013082P02LogH4 : Rat := ((163098147315980114694580 : Rat) / 1465013040686565893640507)
def q11EdgeS001G013082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P02LogP1 : Rat := ((10524378909935508239281 : Rat) / 4395039122059697680921521)
def q11EdgeS001G013082P02LogP2 : Rat := ((110762551439895316647244539114620636751396961 : Rat) / 19316368884435278170289079426596531732391760953441)
def q11EdgeS001G013082P02LogP3 : Rat := ((1165707060384681131165944679398960669929913539166661999702204225041 : Rat) / 84896196943229686861598495916931669219242730023592047017402403662455903761)
def q11EdgeS001G013082P02LogP4 : Rat := ((12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521 : Rat) / 373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481)
def q11EdgeS001G013082P02LogP5 : Rat := ((129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401 : Rat) / 1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601)
def q11EdgeS001G013082P02LogP6 : Rat := ((1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681 : Rat) / 7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121)
theorem q11EdgeS001G013082P02LogH6_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 6 0 = q11EdgeS001G013082P02LogH6 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P02LogH5_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 5 1 = q11EdgeS001G013082P02LogH5 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10524378909935508239281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4395039122059697680921521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH6)) = q11EdgeS001G013082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 5 0 q11EdgeS001G013082P02LogH6 q11EdgeS001G013082P02LogH5 q11EdgeS001G013082P02LogH6_exact hBridge32
theorem q11EdgeS001G013082P02LogH4_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 4 2 = q11EdgeS001G013082P02LogH4 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH4 = N3.frac (163098147315980114694580) (1465013040686565893640507) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10524378909935508239281 : Int) * (1 : Int) * (4395039122059697680921521 : Int) = (956761719085046203571 : Int) * 4395039122059697680921521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH5) = N3.frac (956761719085046203571) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1465013040686565893640507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4395039122059697680921521 + (956761719085046203571 : Int) * 9) * (1465013040686565893640507 : Int) = (163098147315980114694580 : Int) * 9 * 4395039122059697680921521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH5)) = N3.frac (163098147315980114694580) (1465013040686565893640507) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1465013040686565893640507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1465013040686565893640507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163098147315980114694580 : Int) * 1465013040686565893640507 = (163098147315980114694580 : Int) * 1465013040686565893640507 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH5)) = q11EdgeS001G013082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 4 1 q11EdgeS001G013082P02LogH5 q11EdgeS001G013082P02LogH4 q11EdgeS001G013082P02LogH5_exact hBridge32
theorem q11EdgeS001G013082P02LogH3_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 3 3 = q11EdgeS001G013082P02LogH3 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH3 = N3.frac (6450805175058125713598357373290505595593370230007) (45071527397015649064007851995391907375580775558029) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P02LogH4 = N3.frac (163098147315980114694580) (1465013040686565893640507) := rfl
  have hInt19 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1465013040686565893640507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6438789628145092723429693142198843910797253651147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10524378909935508239281 : Int) * (163098147315980114694580 : Int) * (6438789628145092723429693142198843910797253651147 : Int) = (1716506701861855738380604441665954970873796980 : Int) * 4395039122059697680921521 * 1465013040686565893640507 := rfl
  have hBridge23 : ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH4) = N3.frac (1716506701861855738380604441665954970873796980) (6438789628145092723429693142198843910797253651147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6438789628145092723429693142198843910797253651147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45071527397015649064007851995391907375580775558029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6438789628145092723429693142198843910797253651147 + (1716506701861855738380604441665954970873796980 : Int) * 7) * (45071527397015649064007851995391907375580775558029 : Int) = (6450805175058125713598357373290505595593370230007 : Int) * 7 * 6438789628145092723429693142198843910797253651147 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH4)) = N3.frac (6450805175058125713598357373290505595593370230007) (45071527397015649064007851995391907375580775558029) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45071527397015649064007851995391907375580775558029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45071527397015649064007851995391907375580775558029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6450805175058125713598357373290505595593370230007 : Int) * 45071527397015649064007851995391907375580775558029 = (6450805175058125713598357373290505595593370230007 : Int) * 45071527397015649064007851995391907375580775558029 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH4)) = q11EdgeS001G013082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 3 2 q11EdgeS001G013082P02LogH4 q11EdgeS001G013082P02LogH3 q11EdgeS001G013082P02LogH4_exact hBridge32
theorem q11EdgeS001G013082P02LogH2_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 2 4 = q11EdgeS001G013082P02LogH2 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH2 = N3.frac (198430579790551692206232466391172212784926254158061252949298976598541966944) (990455631004346346718649119030869474224498516941907215203028042728652210545) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P02LogH3 = N3.frac (6450805175058125713598357373290505595593370230007) (45071527397015649064007851995391907375580775558029) := rfl
  have hInt19 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45071527397015649064007851995391907375580775558029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198091126200869269343729823806173894844899703388381443040605608545730442109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10524378909935508239281 : Int) * (6450805175058125713598357373290505595593370230007 : Int) * (198091126200869269343729823806173894844899703388381443040605608545730442109 : Int) = (67890717936484572500528516999663588005310153935961981738673610562304967 : Int) * 4395039122059697680921521 * 45071527397015649064007851995391907375580775558029 := rfl
  have hBridge23 : ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH3) = N3.frac (67890717936484572500528516999663588005310153935961981738673610562304967) (198091126200869269343729823806173894844899703388381443040605608545730442109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198091126200869269343729823806173894844899703388381443040605608545730442109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (990455631004346346718649119030869474224498516941907215203028042728652210545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198091126200869269343729823806173894844899703388381443040605608545730442109 + (67890717936484572500528516999663588005310153935961981738673610562304967 : Int) * 5) * (990455631004346346718649119030869474224498516941907215203028042728652210545 : Int) = (198430579790551692206232466391172212784926254158061252949298976598541966944 : Int) * 5 * 198091126200869269343729823806173894844899703388381443040605608545730442109 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH3)) = N3.frac (198430579790551692206232466391172212784926254158061252949298976598541966944) (990455631004346346718649119030869474224498516941907215203028042728652210545) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (990455631004346346718649119030869474224498516941907215203028042728652210545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990455631004346346718649119030869474224498516941907215203028042728652210545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198430579790551692206232466391172212784926254158061252949298976598541966944 : Int) * 990455631004346346718649119030869474224498516941907215203028042728652210545 = (198430579790551692206232466391172212784926254158061252949298976598541966944 : Int) * 990455631004346346718649119030869474224498516941907215203028042728652210545 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH3)) = q11EdgeS001G013082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 2 3 q11EdgeS001G013082P02LogH3 q11EdgeS001G013082P02LogH2 q11EdgeS001G013082P02LogH3_exact hBridge32
theorem q11EdgeS001G013082P02LogH1_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 1 5 = q11EdgeS001G013082P02LogH1 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH1 = N3.frac (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579) (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P02LogH2 = N3.frac (198430579790551692206232466391172212784926254158061252949298976598541966944) (990455631004346346718649119030869474224498516941907215203028042728652210545) := rfl
  have hInt19 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (990455631004346346718649119030869474224498516941907215203028042728652210545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10524378909935508239281 : Int) * (198430579790551692206232466391172212784926254158061252949298976598541966944 : Int) * (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) = (2088358609033957309248899642973771764988721547365552440434554783468127091017766001983567944327264 : Int) * 4395039122059697680921521 * 990455631004346346718649119030869474224498516941907215203028042728652210545 := rfl
  have hBridge23 : ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH2) = N3.frac (2088358609033957309248899642973771764988721547365552440434554783468127091017766001983567944327264) (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 + (2088358609033957309248899642973771764988721547365552440434554783468127091017766001983567944327264 : Int) * 3) * (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) = (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579 : Int) * 3 * 4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH2)) = N3.frac (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579) (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579 : Int) * 4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 = (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579 : Int) * 4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH2)) = q11EdgeS001G013082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 1 4 q11EdgeS001G013082P02LogH2 q11EdgeS001G013082P02LogH1 q11EdgeS001G013082P02LogH2_exact hBridge32
theorem q11EdgeS001G013082P02LogH0_exact : hsum (q11EdgeS001G013082P02LogY ^ 2) 0 6 = q11EdgeS001G013082P02LogH0 := by
  have hBridge1 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt2 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge6 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge8 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P02LogH0 = N3.frac (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044) (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P02LogH1 = N3.frac (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579) (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945) := rfl
  have hInt19 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10524378909935508239281 : Int) * (1453118774251842707340202371471587531700636922748408966271463912786541086312353416985236351048873579 : Int) * (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) = (15293172581367430229483191615320952006579157688339153257120509259666018948372948881923738611682147580976314250468650856699 : Int) * 4395039122059697680921521 * 4353091246928426250092860415485841279806944603603130241493088074009218877664006952949758349313638945 := rfl
  have hBridge23 : ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH1) = N3.frac (15293172581367430229483191615320952006579157688339153257120509259666018948372948881923738611682147580976314250468650856699) (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 + (15293172581367430229483191615320952006579157688339153257120509259666018948372948881923738611682147580976314250468650856699 : Int) * 1) * (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) = (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044 : Int) * 1 * 19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH1)) = N3.frac (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044) (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044 : Int) * 19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 = (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044 : Int) * 19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P02LogY ^ 2) * q11EdgeS001G013082P02LogH1)) = q11EdgeS001G013082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 0 5 q11EdgeS001G013082P02LogH1 q11EdgeS001G013082P02LogH0 q11EdgeS001G013082P02LogH1_exact hBridge32
theorem q11EdgeS001G013082P02LogP0_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P02LogP0 := by
  have hBridge1 : q11EdgeS001G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P02LogP1_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P02LogP1 := by
  have hBridge1 : q11EdgeS001G013082P02LogP1 = N3.frac (10524378909935508239281) (4395039122059697680921521) := rfl
  have hBridge2 : q11EdgeS001G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt4 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge8 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge10 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10524378909935508239281 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 1 * 4395039122059697680921521 := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogP0 * (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10524378909935508239281 : Int) * 4395039122059697680921521 = (10524378909935508239281 : Int) * 4395039122059697680921521 := rfl
  have hBridge19 : (q11EdgeS001G013082P02LogP0 * (q11EdgeS001G013082P02LogY ^ 2)) = q11EdgeS001G013082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 0 q11EdgeS001G013082P02LogP0 q11EdgeS001G013082P02LogP1 q11EdgeS001G013082P02LogP0_exact hBridge19
theorem q11EdgeS001G013082P02LogP2_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P02LogP2 := by
  have hBridge1 : q11EdgeS001G013082P02LogP2 = N3.frac (110762551439895316647244539114620636751396961) (19316368884435278170289079426596531732391760953441) := rfl
  have hBridge2 : q11EdgeS001G013082P02LogP1 = N3.frac (10524378909935508239281) (4395039122059697680921521) := rfl
  have hBridge3 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt4 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge8 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge10 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge9.trans hBridge8
  have hInt11 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19316368884435278170289079426596531732391760953441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10524378909935508239281 : Int) * (10524378909935508239281 : Int) * (19316368884435278170289079426596531732391760953441 : Int) = (110762551439895316647244539114620636751396961 : Int) * 4395039122059697680921521 * 4395039122059697680921521 := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogP1 * (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (110762551439895316647244539114620636751396961) (19316368884435278170289079426596531732391760953441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19316368884435278170289079426596531732391760953441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19316368884435278170289079426596531732391760953441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110762551439895316647244539114620636751396961 : Int) * 19316368884435278170289079426596531732391760953441 = (110762551439895316647244539114620636751396961 : Int) * 19316368884435278170289079426596531732391760953441 := rfl
  have hBridge19 : (q11EdgeS001G013082P02LogP1 * (q11EdgeS001G013082P02LogY ^ 2)) = q11EdgeS001G013082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 1 q11EdgeS001G013082P02LogP1 q11EdgeS001G013082P02LogP2 q11EdgeS001G013082P02LogP1_exact hBridge19
theorem q11EdgeS001G013082P02LogP3_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P02LogP3 := by
  have hBridge1 : q11EdgeS001G013082P02LogP3 = N3.frac (1165707060384681131165944679398960669929913539166661999702204225041) (84896196943229686861598495916931669219242730023592047017402403662455903761) := rfl
  have hBridge2 : q11EdgeS001G013082P02LogP2 = N3.frac (110762551439895316647244539114620636751396961) (19316368884435278170289079426596531732391760953441) := rfl
  have hBridge3 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt4 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge8 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge10 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge9.trans hBridge8
  have hInt11 : (19316368884435278170289079426596531732391760953441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84896196943229686861598495916931669219242730023592047017402403662455903761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110762551439895316647244539114620636751396961 : Int) * (10524378909935508239281 : Int) * (84896196943229686861598495916931669219242730023592047017402403662455903761 : Int) = (1165707060384681131165944679398960669929913539166661999702204225041 : Int) * 19316368884435278170289079426596531732391760953441 * 4395039122059697680921521 := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogP2 * (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (1165707060384681131165944679398960669929913539166661999702204225041) (84896196943229686861598495916931669219242730023592047017402403662455903761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84896196943229686861598495916931669219242730023592047017402403662455903761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84896196943229686861598495916931669219242730023592047017402403662455903761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1165707060384681131165944679398960669929913539166661999702204225041 : Int) * 84896196943229686861598495916931669219242730023592047017402403662455903761 = (1165707060384681131165944679398960669929913539166661999702204225041 : Int) * 84896196943229686861598495916931669219242730023592047017402403662455903761 := rfl
  have hBridge19 : (q11EdgeS001G013082P02LogP2 * (q11EdgeS001G013082P02LogY ^ 2)) = q11EdgeS001G013082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 2 q11EdgeS001G013082P02LogP2 q11EdgeS001G013082P02LogP3 q11EdgeS001G013082P02LogP2_exact hBridge19
theorem q11EdgeS001G013082P02LogP4_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P02LogP4 := by
  have hBridge1 : q11EdgeS001G013082P02LogP4 = N3.frac (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521) (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481) := rfl
  have hBridge2 : q11EdgeS001G013082P02LogP3 = N3.frac (1165707060384681131165944679398960669929913539166661999702204225041) (84896196943229686861598495916931669219242730023592047017402403662455903761) := rfl
  have hBridge3 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt4 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge8 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge10 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge9.trans hBridge8
  have hInt11 : (84896196943229686861598495916931669219242730023592047017402403662455903761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1165707060384681131165944679398960669929913539166661999702204225041 : Int) * (10524378909935508239281 : Int) * (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 : Int) = (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521 : Int) * 84896196943229686861598495916931669219242730023592047017402403662455903761 * 4395039122059697680921521 := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogP3 * (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521) (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521 : Int) * 373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 = (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521 : Int) * 373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 := rfl
  have hBridge19 : (q11EdgeS001G013082P02LogP3 * (q11EdgeS001G013082P02LogY ^ 2)) = q11EdgeS001G013082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 3 q11EdgeS001G013082P02LogP3 q11EdgeS001G013082P02LogP4 q11EdgeS001G013082P02LogP3_exact hBridge19
theorem q11EdgeS001G013082P02LogP5_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P02LogP5 := by
  have hBridge1 : q11EdgeS001G013082P02LogP5 = N3.frac (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401) (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601) := rfl
  have hBridge2 : q11EdgeS001G013082P02LogP4 = N3.frac (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521) (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481) := rfl
  have hBridge3 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt4 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge8 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge10 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge9.trans hBridge8
  have hInt11 : (373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12268342801475456083111034154488864792784464289466664602296009626187649681171785000035521 : Int) * (10524378909935508239281 : Int) * (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 : Int) = (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401 : Int) * 373122106879579392865102321327357823983452394594554020699407549200790189514057738824265001369740481 * 4395039122059697680921521 := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogP4 * (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401) (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401 : Int) * 1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 = (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401 : Int) * 1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 := rfl
  have hBridge19 : (q11EdgeS001G013082P02LogP4 * (q11EdgeS001G013082P02LogY ^ 2)) = q11EdgeS001G013082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 4 q11EdgeS001G013082P02LogP4 q11EdgeS001G013082P02LogP5 q11EdgeS001G013082P02LogP4_exact hBridge19
theorem q11EdgeS001G013082P02LogP6_exact : (q11EdgeS001G013082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P02LogP6 := by
  have hBridge1 : q11EdgeS001G013082P02LogP6 = N3.frac (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681) (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121) := rfl
  have hBridge2 : q11EdgeS001G013082P02LogP5 = N3.frac (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401) (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601) := rfl
  have hBridge3 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hInt4 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge8 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge10 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge9.trans hBridge8
  have hInt11 : (1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129116688239707399855353553809928900663222403795744900899750776801347982456171943601997059065505705773167500401 : Int) * (10524378909935508239281 : Int) * (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 : Int) = (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681 : Int) * 1639886257041091299028395156950384648538362893741214824779088430749207339998789703727313914540431550808143519245028697791601 * 4395039122059697680921521 := rfl
  have hBridge15 : (q11EdgeS001G013082P02LogP5 * (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681) (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681 : Int) * 7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 = (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681 : Int) * 7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 := rfl
  have hBridge19 : (q11EdgeS001G013082P02LogP5 * (q11EdgeS001G013082P02LogY ^ 2)) = q11EdgeS001G013082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02LogY ^ 2) 5 q11EdgeS001G013082P02LogP5 q11EdgeS001G013082P02LogP6 q11EdgeS001G013082P02LogP5_exact hBridge19
def q11EdgeS001G013082P02LogPositive : QI := ⟨((1416552225475 : Rat) / 1099511627776), ((1416552225477 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P02LogPositive_exact : logPos q11EdgeS001G013082P02LogArgument q11EdgeS001G013082P02LogK = q11EdgeS001G013082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P02LogArgument q11EdgeS001G013082P02LogK q11EdgeS001G013082P02LogDown q11EdgeS001G013082P02LogUp q11EdgeS001G013082P02LogY q11EdgeS001G013082P02LogH0 q11EdgeS001G013082P02LogP6 q11EdgeS001G013082P02LogPositive
    q11EdgeS001G013082P02LogDown_exact q11EdgeS001G013082P02LogUp_exact q11EdgeS001G013082P02LogY_exact q11EdgeS001G013082P02LogH0_exact q11EdgeS001G013082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02LogDown = N3.frac (996923232185) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P02LogUp = N3.frac (498461616093) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082P02LogY = N3.frac (-102588395591) (2096434859961) := rfl
  have hBridge7 : q11EdgeS001G013082P02LogH0 = N3.frac (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044) (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345) := rfl
  have hBridge8 : q11EdgeS001G013082P02LogP6 = N3.frac (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681) (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (996923232185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996923232184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096434859961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096434859960 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102588395591 : Int) * 1 < (0 : Int) * 2096434859961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102588395590 rfl
  have hBridge16 : q11EdgeS001G013082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082P02LogY) = N3.frac (102588395591) (2096434859961) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102588395591) (2096434859961))
  have hInt18 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102588395591 : Int) * (19147299504727432585560760022703141851620812918002512109013152201333751652267586159033919408250050240342650705442470125092044 : Int) * (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) = (-1964290736090336228717291203775688057432664180161044757771208974652319392322977001069647962640768783101896477959467341885141865158778004 : Int) * 2096434859961 * 19132006332146065155331276831087820899614233760314172955756031692074085633319213210151995669638368092761674391192001474235345 := rfl
  have hBridge22 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0) = N3.frac (-1964290736090336228717291203775688057432664180161044757771208974652319392322977001069647962640768783101896477959467341885141865158778004) (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1964290736090336228717291203775688057432664180161044757771208974652319392322977001069647962640768783101896477959467341885141865158778004 : Int) * (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) = (-3928581472180672457434582407551376114865328360322089515542417949304638784645954002139295925281537566203792955918934683770283730317556008 : Int) * 1 * 40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) = N3.frac (-3928581472180672457434582407551376114865328360322089515542417949304638784645954002139295925281537566203792955918934683770283730317556008) (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15109769673506979169707689865500652953529567991350645461135745163806131131205785653960750196043604675405292289413689859610934366438930387362677517420262854200281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102588395591 : Int) * (1358872950630694621045835061364720754136046653679466323100301922125032871228579092297350431419531401019994981394248607583431371451681 : Int) * (15109769673506979169707689865500652953529567991350645461135745163806131131205785653960750196043604675405292289413689859610934366438930387362677517420262854200281 : Int) = (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * 2096434859961 * 7207364255423641627324023742367215683239444607879199166170626418264570148160054870361673119663593996463201558895922347145036186804099793803293945121 := rfl
  have hBridge32 : ((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) = N3.frac (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471) (15109769673506979169707689865500652953529567991350645461135745163806131131205785653960750196043604675405292289413689859610934366438930387362677517420262854200281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096434859961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102588395591 : Int) * (-102588395591 : Int) * (4395039122059697680921521 : Int) = (10524378909935508239281 : Int) * 2096434859961 * 2096434859961 := rfl
  have hBridge37 : (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) = N3.frac (10524378909935508239281) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082P02LogY ^ 2) = (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogY) := pow_two q11EdgeS001G013082P02LogY
  have hBridge39 : (q11EdgeS001G013082P02LogY ^ 2) = N3.frac (10524378909935508239281) (4395039122059697680921521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4395039122059697680921521 - (10524378909935508239281 : Int) * 1) * (4395039122059697680921521 : Int) = (4384514743149762172682240 : Int) * 1 * 4395039122059697680921521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2)) = N3.frac (4384514743149762172682240) (4395039122059697680921521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15109769673506979169707689865500652953529567991350645461135745163806131131205785653960750196043604675405292289413689859610934366438930387362677517420262854200281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4395039122059697680921521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15073587756379625779765014345248872674131593822560433532607462538675678242777329612754892536520085490991055186663030988523787098758908242966351445582863285616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4384514743149762172682240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * 4395039122059697680921521 * (15073587756379625779765014345248872674131593822560433532607462538675678242777329612754892536520085490991055186663030988523787098758908242966351445582863285616640 : Int) = (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * 15109769673506979169707689865500652953529567991350645461135745163806131131205785653960750196043604675405292289413689859610934366438930387362677517420262854200281 * (4384514743149762172682240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))) = N3.frac (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471) (15073587756379625779765014345248872674131593822560433532607462538675678242777329612754892536520085490991055186663030988523787098758908242966351445582863285616640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15073587756379625779765014345248872674131593822560433532607462538675678242777329612754892536520085490991055186663030988523787098758908242966351445582863285616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * (7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 : Int) = (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * 1 * 15073587756379625779765014345248872674131593822560433532607462538675678242777329612754892536520085490991055186663030988523787098758908242966351445582863285616640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2)))) = N3.frac (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471) (7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G013082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G013082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498461616093 : Int) * 1099511627776 - (996923232185 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G013082P02LogUp - q11EdgeS001G013082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996923232185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (996923232185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (996923232185 : Int) = (1 : Int) * 1099511627776 * (996923232185 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082P02LogUp - q11EdgeS001G013082P02LogDown) / q11EdgeS001G013082P02LogDown) = N3.frac (1) (996923232185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3928581472180672457434582407551376114865328360322089515542417949304638784645954002139295925281537566203792955918934683770283730317556008 : Int) * 7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 - (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * 40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545) * (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 : Int) = (-5167477015332347669664851829832978824419673861246297879736889435475933467093894661546996385586055882266797853517161837018476603140245777180345627891474225638673 : Int) * 40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 * 7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) = N3.frac (-5167477015332347669664851829832978824419673861246297879736889435475933467093894661546996385586055882266797853517161837018476603140245777180345627891474225638673) (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5167477015332347669664851829832978824419673861246297879736889435475933467093894661546996385586055882266797853517161837018476603140245777180345627891474225638673 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240) * (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 : Int) = (6482126900145511434852899558392045460421247892528091135257338500135203693679738802240737046507530179577352714569069316858685129158369528180136779539266595118667448250611411391 : Int) * 52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogK : Rat) * L2.lo)) = N3.frac (6482126900145511434852899558392045460421247892528091135257338500135203693679738802240737046507530179577352714569069316858685129158369528180136779539266595118667448250611411391) (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3928581472180672457434582407551376114865328360322089515542417949304638784645954002139295925281537566203792955918934683770283730317556008 : Int) * 7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 + (139404595817211112730965961418221733056556603540500866867975995158500547557476034105432287059621403051685706052107860886969980071684714369938471 : Int) * 40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545) * (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 : Int) = (-5167477015332345718000510388877400590896214006142035087944439868463797315429962442539330580921578406214779018817519113418591873630193359600624624305473046500079 : Int) * 40109005015705601356514107055944919658975415192226561619863929749254413588324686741835700305202990632061391510046483542501881044631521545 * 7536793878189812889882507172624436337065796911280216766303731269337839121388664806377446268260042745495527593331515494261893549379454121483175722791431642808320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) = N3.frac (-5167477015332345718000510388877400590896214006142035087944439868463797315429962442539330580921578406214779018817519113418591873630193359600624624305473046500079) (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996923232185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10551511429465738045835510041674210871892115675792303472825223777072974769944130728928424775564059843693738630664121691966650969131235770076446011908004299931648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5167477015332345718000510388877400590896214006142035087944439868463797315429962442539330580921578406214779018817519113418591873630193359600624624305473046500079 : Int) * 996923232185 + (1 : Int) * 52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240) * (10551511429465738045835510041674210871892115675792303472825223777072974769944130728928424775564059843693738630664121691966650969131235770076446011908004299931648 : Int) = (-1033495403055885067425711466369231691087197411057517993212959061682733825469777088874221825911918627629934370107833158762060414139500822774462991206679593835875 : Int) * 52757557147328690229177550208371054359460578378961517364126118885364873849720653644642123877820299218468693153320608459833254845656178850382230059540021499658240 * 996923232185 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogUp - q11EdgeS001G013082P02LogDown) / q11EdgeS001G013082P02LogDown)) = N3.frac (-1033495403055885067425711466369231691087197411057517993212959061682733825469777088874221825911918627629934370107833158762060414139500822774462991206679593835875) (10551511429465738045835510041674210871892115675792303472825223777072974769944130728928424775564059843693738630664121691966650969131235770076446011908004299931648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10551511429465738045835510041674210871892115675792303472825223777072974769944130728928424775564059843693738630664121691966650969131235770076446011908004299931648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1033495403055885067425711466369231691087197411057517993212959061682733825469777088874221825911918627629934370107833158762060414139500822774462991206679593835875 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10551511429465738045835510041674210871892115675792303472825223777072974769944130728928424775564059843693738630664121691966650969131235770076446011908004299931648) * (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 : Int) = (6482126900150558501793379753655095325137018795769768421633434775829114995719196262162251271868963595124381280045833675536083040110878729251656362435440893801839908817998042689 : Int) * 10551511429465738045835510041674210871892115675792303472825223777072974769944130728928424775564059843693738630664121691966650969131235770076446011908004299931648 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogUp - q11EdgeS001G013082P02LogDown) / q11EdgeS001G013082P02LogDown)) + ((q11EdgeS001G013082P02LogK : Rat) * L2.hi)) = N3.frac (6482126900150558501793379753655095325137018795769768421633434775829114995719196262162251271868963595124381280045833675536083040110878729251656362435440893801839908817998042689) (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416552225475 : Int) * 5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 ≤ (6482126900145511434852899558392045460421247892528091135257338500135203693679738802240737046507530179577352714569069316858685129158369528180136779539266595118667448250611411391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939474273229502848185799561097632977121953471596019299032450254041141625577823097166783945803237847888213728721373309203874458105227980904137433941895510053996525759198396416 rfl
  have hInt115 : (6482126900145511434852899558392045460421247892528091135257338500135203693679738802240737046507530179577352714569069316858685129158369528180136779539266595118667448250611411391 : Int) * 1099511627776 < ((1416552225475 : Int)+1) * 5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4091878451544732899073106823215097274138859133209118083868371325449984802045988018540816063907102577457082478069608790313304539473982190831838790913529513946003474240801603583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogK : Rat) * L2.lo))) = N3.frac (1416552225475) 1099511627776 := root129_rdn_cert (1416552225475 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416552225477 : Int)-1) * 5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 < (6482126900150558501793379753655095325137018795769768421633434775829114995719196262162251271868963595124381280045833675536083040110878729251656362435440893801839908817998042689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457430335677082701693174436678756127815529134659006140835308312117475536164399111348540596845700929870295036896878741141985762289797793201332757236635904236444042564326129663 rfl
  have hInt119 : (6482126900150558501793379753655095325137018795769768421633434775829114995719196262162251271868963595124381280045833675536083040110878729251656362435440893801839908817998042689 : Int) * 1099511627776 ≤ (1416552225477 : Int) * 5031352724774235747258906384312730251260812604805137382900821579491126427623811115707600009710340425345296206790982099517178997579210171735976224855425024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3573922389097153045565731947633974123445283470146131242065513267373650891459412004359059412864639495475001169894103358375193235289412378534643467618789119763555957435673870336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogUp - q11EdgeS001G013082P02LogDown) / q11EdgeS001G013082P02LogDown)) + ((q11EdgeS001G013082P02LogK : Rat) * L2.hi))) = N3.frac (1416552225477) 1099511627776 := root129_rup_cert (1416552225477 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082P02LogPositive.lo = N3.frac (1416552225475) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082P02LogPositive.hi = N3.frac (1416552225477) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416552225475 : Int) * 1099511627776 = (1416552225475 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogK : Rat) * L2.lo))) = q11EdgeS001G013082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416552225477 : Int) * 1099511627776 = (1416552225477 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082P02LogY * q11EdgeS001G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P02LogY) * q11EdgeS001G013082P02LogP6) / ((1 : Rat) - (q11EdgeS001G013082P02LogY ^ 2))))) + ((q11EdgeS001G013082P02LogUp - q11EdgeS001G013082P02LogDown) / q11EdgeS001G013082P02LogDown)) + ((q11EdgeS001G013082P02LogK : Rat) * L2.hi))) = q11EdgeS001G013082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082P02LogValue : QI := ⟨((1416552225475 : Rat) / 1099511627776), ((1416552225477 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P02LogValue_exact : logI q11EdgeS001G013082P02LogArgument = q11EdgeS001G013082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P02LogArgument q11EdgeS001G013082P02LogK q11EdgeS001G013082P02LogPositive q11EdgeS001G013082P02LogValue q11EdgeS001G013082P02LogK_exact q11EdgeS001G013082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02LogArgument = N3.frac (22210834323345231639469339246175790003881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (22210834323345231639469339246175790003881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22210834323345231639469339246175790003880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P02LogPositive.lo = N3.frac (1416552225475) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082P02LogPositive.hi = N3.frac (1416552225477) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082P02LogValue.lo = N3.frac (1416552225475) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082P02LogValue.hi = N3.frac (1416552225477) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416552225475 : Int) * 1099511627776 = (1416552225475 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082P02LogPositive.lo = q11EdgeS001G013082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416552225477 : Int) * 1099511627776 = (1416552225477 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082P02LogPositive.hi = q11EdgeS001G013082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P02AtanMagnitude : Rat := ((148851872730015844109 : Rat) / 7345359631250000000)
def q11EdgeS001G013082P02AtanReduced : Rat := ((7345359631250000000 : Rat) / 148851872730015844109)
def q11EdgeS001G013082P02AtanRatio : Rat := ((7345359631250000000 : Rat) / 148851872730015844109)
def q11EdgeS001G013082P02AtanDown : Rat := ((54257351127 : Rat) / 1099511627776)
def q11EdgeS001G013082P02AtanUp : Rat := ((6782168891 : Rat) / 137438953472)
def q11EdgeS001G013082P02AtanIndex : Nat := 0
theorem q11EdgeS001G013082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P02AtanArgument = q11EdgeS001G013082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P02AtanArgument = N3.frac (148851872730015844109) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (148851872730015844109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148851872730015844109 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P02AtanMagnitude = N3.frac (148851872730015844109) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148851872730015844109 : Int) * 7345359631250000000 = (148851872730015844109 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082P02AtanArgument = q11EdgeS001G013082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P02AtanMagnitude = q11EdgeS001G013082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P02AtanMagnitude = N3.frac (148851872730015844109) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (148851872730015844109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141506513098765844108 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (148851872730015844109 : Int) = (7345359631250000000 : Int) * 1 * (148851872730015844109 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P02AtanMagnitude) = N3.frac (7345359631250000000) (148851872730015844109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P02AtanReduced = N3.frac (7345359631250000000) (148851872730015844109) := rfl
  have hInt14 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 148851872730015844109 = (7345359631250000000 : Int) * 148851872730015844109 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P02AtanMagnitude) = q11EdgeS001G013082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P02AtanIndex_exact : atIdx q11EdgeS001G013082P02AtanReduced = q11EdgeS001G013082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P02AtanReduced = N3.frac (7345359631250000000) (148851872730015844109) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148851872730015844109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148851872730015844108 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 148851872730015844109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90088995680015844108 rfl
  have hBridge13 : q11EdgeS001G013082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P02AtanIndex]
theorem q11EdgeS001G013082P02AtanRatio_exact : (q11EdgeS001G013082P02AtanReduced - (q11EdgeS001G013082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P02AtanReduced * ((q11EdgeS001G013082P02AtanIndex : Rat) / 4)) = q11EdgeS001G013082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P02AtanReduced = N3.frac (7345359631250000000) (148851872730015844109) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 148851872730015844109) * (148851872730015844109 : Int) = (7345359631250000000 : Int) * 148851872730015844109 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P02AtanReduced - ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (148851872730015844109) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148851872730015844109 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P02AtanReduced * ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P02AtanReduced * ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (148851872730015844109 : Int) = (7345359631250000000 : Int) * 148851872730015844109 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P02AtanReduced - ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P02AtanReduced * ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (148851872730015844109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P02AtanRatio = N3.frac (7345359631250000000) (148851872730015844109) := rfl
  have hInt35 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148851872730015844109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 148851872730015844109 = (7345359631250000000 : Int) * 148851872730015844109 := rfl
  have hBridge38 : ((q11EdgeS001G013082P02AtanReduced - ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P02AtanReduced * ((q11EdgeS001G013082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P02AtanDown_exact : rdn q11EdgeS001G013082P02AtanRatio = q11EdgeS001G013082P02AtanDown := by
  have hBridge1 : q11EdgeS001G013082P02AtanRatio = N3.frac (7345359631250000000) (148851872730015844109) := rfl
  have hInt2 : 0 < (148851872730015844109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54257351127 : Int) * 148851872730015844109 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131820891504692539157 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((54257351127 : Int)+1) * 148851872730015844109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17030981225323304951 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P02AtanRatio) = N3.frac (54257351127) 1099511627776 := root129_rdn_cert (54257351127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54257351127 : Int) * 1099511627776 = (54257351127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P02AtanRatio) = q11EdgeS001G013082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P02AtanUp_exact : rup q11EdgeS001G013082P02AtanRatio = q11EdgeS001G013082P02AtanUp := by
  have hBridge1 : q11EdgeS001G013082P02AtanRatio = N3.frac (7345359631250000000) (148851872730015844109) := rfl
  have hInt2 : 0 < (148851872730015844109 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54257351128 : Int)-1) * 148851872730015844109 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131820891504692539156 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (54257351128 : Int) * 148851872730015844109 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17030981225323304952 rfl
  have hBridge5 : (rup q11EdgeS001G013082P02AtanRatio) = N3.frac (54257351128) 1099511627776 := root129_rup_cert (54257351128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P02AtanUp = N3.frac (6782168891) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54257351128 : Int) * 137438953472 = (6782168891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P02AtanRatio) = q11EdgeS001G013082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P02AtanH0 : Rat := ((141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G013082P02AtanH1 : Rat := ((117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G013082P02AtanH2 : Rat := ((19401576595860933186641466473194388324426855305472205496764299651934157451 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G013082P02AtanH3 : Rat := ((16046130235043365664994547255564501642553257966311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G013082P02AtanH4 : Rat := ((13271689274399053808236775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P02AtanP1 : Rat := ((2943860151318568170129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082P02AtanP2 : Rat := ((8666312590521383083940988937977339487876641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082P02AtanP3 : Rat := ((25512412294106291317947676049140595911148863158753466503053056689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082P02AtanP4 : Rat := ((75104973916629445669413478820707308993967474804469629678053928078004208900214833442881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082P02AtanP5 : Rat := ((221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082P02AtanP6 : Rat := ((650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082P02AtanH6_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 6 0 = q11EdgeS001G013082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P02AtanH5_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 5 1 = q11EdgeS001G013082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2943860151318568170129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH6)) = q11EdgeS001G013082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P02AtanDown ^ 2) 5 0 q11EdgeS001G013082P02AtanH6 q11EdgeS001G013082P02AtanH5 q11EdgeS001G013082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3e3ce850708d9064 : q11EdgeS001G013082P02AtanH4 = N3.frac (13271689274399053808236775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanH4_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 4 2 = q11EdgeS001G013082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH4 = N3.frac (13271689274399053808236775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e3ce850708d9064
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2943860151318568170129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2943860151318568170129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH5) = N3.frac (-2943860151318568170129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2943860151318568170129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271689274399053808236775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH5)) = N3.frac (13271689274399053808236775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271689274399053808236775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271689274399053808236775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH5)) = q11EdgeS001G013082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P02AtanDown ^ 2) 4 1 q11EdgeS001G013082P02AtanH5 q11EdgeS001G013082P02AtanH4 q11EdgeS001G013082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d397f42bb9fb684 : q11EdgeS001G013082P02AtanH3 = N3.frac (16046130235043365664994547255564501642553257966311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanH3_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 3 3 = q11EdgeS001G013082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH3 = N3.frac (16046130235043365664994547255564501642553257966311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d397f42bb9fb684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P02AtanH4 = N3.frac (13271689274399053808236775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3e3ce850708d9064
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2943860151318568170129 : Int) * (13271689274399053808236775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4341110799509490749426557759230224808857143775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH4) = N3.frac (-4341110799509490749426557759230224808857143775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4341110799509490749426557759230224808857143775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16046130235043365664994547255564501642553257966311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH4)) = N3.frac (16046130235043365664994547255564501642553257966311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16046130235043365664994547255564501642553257966311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16046130235043365664994547255564501642553257966311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH4)) = q11EdgeS001G013082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P02AtanDown ^ 2) 3 2 q11EdgeS001G013082P02AtanH4 q11EdgeS001G013082P02AtanH3 q11EdgeS001G013082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8fa6eaccb4bc985a : q11EdgeS001G013082P02AtanH2 = N3.frac (19401576595860933186641466473194388324426855305472205496764299651934157451) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanH2_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 2 4 = q11EdgeS001G013082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH2 = N3.frac (19401576595860933186641466473194388324426855305472205496764299651934157451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fa6eaccb4bc985a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P02AtanH3 = N3.frac (16046130235043365664994547255564501642553257966311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4d397f42bb9fb684
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2943860151318568170129 : Int) * (16046130235043365664994547255564501642553257966311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-6748223340258887754961206995543069935093512031920608514673712456932017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH3) = N3.frac (-6748223340258887754961206995543069935093512031920608514673712456932017) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-6748223340258887754961206995543069935093512031920608514673712456932017 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19401576595860933186641466473194388324426855305472205496764299651934157451 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH3)) = N3.frac (19401576595860933186641466473194388324426855305472205496764299651934157451) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19401576595860933186641466473194388324426855305472205496764299651934157451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19401576595860933186641466473194388324426855305472205496764299651934157451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH3)) = q11EdgeS001G013082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P02AtanDown ^ 2) 2 3 q11EdgeS001G013082P02AtanH3 q11EdgeS001G013082P02AtanH2 q11EdgeS001G013082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5919347b75641f7c : q11EdgeS001G013082P02AtanH1 = N3.frac (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanH1_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 1 5 = q11EdgeS001G013082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH1 = N3.frac (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5919347b75641f7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P02AtanH2 = N3.frac (19401576595860933186641466473194388324426855305472205496764299651934157451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fa6eaccb4bc985a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2943860151318568170129 : Int) * (19401576595860933186641466473194388324426855305472205496764299651934157451 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-57115528213309957499588309115266170266658518765846663687377717010126194566289531255756440981179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH2) = N3.frac (-57115528213309957499588309115266170266658518765846663687377717010126194566289531255756440981179) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-57115528213309957499588309115266170266658518765846663687377717010126194566289531255756440981179 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH2)) = N3.frac (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH2)) = q11EdgeS001G013082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P02AtanDown ^ 2) 1 4 q11EdgeS001G013082P02AtanH2 q11EdgeS001G013082P02AtanH1 q11EdgeS001G013082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1aa355144291e040 : q11EdgeS001G013082P02AtanH0 = N3.frac (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanH0_exact : hsum (-q11EdgeS001G013082P02AtanDown ^ 2) 0 6 = q11EdgeS001G013082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge8 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (-2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P02AtanH0 = N3.frac (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1aa355144291e040
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P02AtanH1 = N3.frac (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5919347b75641f7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2943860151318568170129 : Int) * (117307940391010124659227428911979567792348773173318362356025155279191706334236361657495645458568143 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-115112723716782880177935995531588065957811118785771532097754348214171211567412632698605519106435307635430465133321200149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH1) = N3.frac (-115112723716782880177935995531588065957811118785771532097754348214171211567412632698605519106435307635430465133321200149) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-115112723716782880177935995531588065957811118785771532097754348214171211567412632698605519106435307635430465133321200149 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH1)) = N3.frac (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P02AtanDown ^ 2)) * q11EdgeS001G013082P02AtanH1)) = q11EdgeS001G013082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P02AtanDown ^ 2) 0 5 q11EdgeS001G013082P02AtanH1 q11EdgeS001G013082P02AtanH0 q11EdgeS001G013082P02AtanH1_exact hBridge33
theorem q11EdgeS001G013082P02AtanP0_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ebb099bf0a0cda27 : q11EdgeS001G013082P02AtanP1 = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanP1_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP1 = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebb099bf0a0cda27
  have hBridge2 : q11EdgeS001G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge10 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2943860151318568170129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02AtanP0 * (q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2943860151318568170129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2943860151318568170129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P02AtanP0 * (q11EdgeS001G013082P02AtanDown ^ 2)) = q11EdgeS001G013082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02AtanDown ^ 2) 0 q11EdgeS001G013082P02AtanP0 q11EdgeS001G013082P02AtanP1 q11EdgeS001G013082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b0ae5a73fd28f33b : q11EdgeS001G013082P02AtanP2 = N3.frac (8666312590521383083940988937977339487876641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanP2_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP2 = N3.frac (8666312590521383083940988937977339487876641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0ae5a73fd28f33b
  have hBridge2 : q11EdgeS001G013082P02AtanP1 = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebb099bf0a0cda27
  have hBridge3 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge10 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2943860151318568170129 : Int) * (2943860151318568170129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8666312590521383083940988937977339487876641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02AtanP1 * (q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (8666312590521383083940988937977339487876641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8666312590521383083940988937977339487876641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8666312590521383083940988937977339487876641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P02AtanP1 * (q11EdgeS001G013082P02AtanDown ^ 2)) = q11EdgeS001G013082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02AtanDown ^ 2) 1 q11EdgeS001G013082P02AtanP1 q11EdgeS001G013082P02AtanP2 q11EdgeS001G013082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2851516d71d0dd46 : q11EdgeS001G013082P02AtanP3 = N3.frac (25512412294106291317947676049140595911148863158753466503053056689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanP3_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP3 = N3.frac (25512412294106291317947676049140595911148863158753466503053056689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2851516d71d0dd46
  have hBridge2 : q11EdgeS001G013082P02AtanP2 = N3.frac (8666312590521383083940988937977339487876641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0ae5a73fd28f33b
  have hBridge3 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge10 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8666312590521383083940988937977339487876641 : Int) * (2943860151318568170129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25512412294106291317947676049140595911148863158753466503053056689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02AtanP2 * (q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (25512412294106291317947676049140595911148863158753466503053056689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25512412294106291317947676049140595911148863158753466503053056689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25512412294106291317947676049140595911148863158753466503053056689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P02AtanP2 * (q11EdgeS001G013082P02AtanDown ^ 2)) = q11EdgeS001G013082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02AtanDown ^ 2) 2 q11EdgeS001G013082P02AtanP2 q11EdgeS001G013082P02AtanP3 q11EdgeS001G013082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_56c293b1e42d8c0d : q11EdgeS001G013082P02AtanP4 = N3.frac (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanP4_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP4 = N3.frac (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56c293b1e42d8c0d
  have hBridge2 : q11EdgeS001G013082P02AtanP3 = N3.frac (25512412294106291317947676049140595911148863158753466503053056689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2851516d71d0dd46
  have hBridge3 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge10 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25512412294106291317947676049140595911148863158753466503053056689 : Int) * (2943860151318568170129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02AtanP3 * (q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P02AtanP3 * (q11EdgeS001G013082P02AtanDown ^ 2)) = q11EdgeS001G013082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02AtanDown ^ 2) 3 q11EdgeS001G013082P02AtanP3 q11EdgeS001G013082P02AtanP4 q11EdgeS001G013082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_732e83fe47f2ce84 : q11EdgeS001G013082P02AtanP5 = N3.frac (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanP5_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP5 = N3.frac (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_732e83fe47f2ce84
  have hBridge2 : q11EdgeS001G013082P02AtanP4 = N3.frac (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56c293b1e42d8c0d
  have hBridge3 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge10 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75104973916629445669413478820707308993967474804469629678053928078004208900214833442881 : Int) * (2943860151318568170129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02AtanP4 * (q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P02AtanP4 * (q11EdgeS001G013082P02AtanDown ^ 2)) = q11EdgeS001G013082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02AtanDown ^ 2) 4 q11EdgeS001G013082P02AtanP4 q11EdgeS001G013082P02AtanP5 q11EdgeS001G013082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_86628d68968dad44 : q11EdgeS001G013082P02AtanP6 = N3.frac (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanP6_exact : (q11EdgeS001G013082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P02AtanP6 = N3.frac (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_86628d68968dad44
  have hBridge2 : q11EdgeS001G013082P02AtanP5 = N3.frac (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_732e83fe47f2ce84
  have hBridge3 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54257351127 : Int) * (54257351127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2943860151318568170129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P02AtanDown ^ 2) = (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanDown) := pow_two q11EdgeS001G013082P02AtanDown
  have hBridge10 : (q11EdgeS001G013082P02AtanDown ^ 2) = N3.frac (2943860151318568170129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221098539878985875447612776552827395994385572766678661847152720094748521449212358315301205579912113211901649 : Int) * (2943860151318568170129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P02AtanP5 * (q11EdgeS001G013082P02AtanDown ^ 2)) = N3.frac (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P02AtanP5 * (q11EdgeS001G013082P02AtanDown ^ 2)) = q11EdgeS001G013082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P02AtanDown ^ 2) 5 q11EdgeS001G013082P02AtanP5 q11EdgeS001G013082P02AtanP6 q11EdgeS001G013082P02AtanP5_exact hBridge19
def q11EdgeS001G013082P02AtanSeries : QI := ⟨((121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Rat) / (715 * 2 ^ 520)), ((121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G013082P02AtanShifted : QI := ⟨((121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Rat) / (715 * 2 ^ 520)), ((121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G013082P02AtanPositive : QI := ⟨((71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739 : Rat) / (13637542724609375 * 2 ^ 520)), ((71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G013082P02AtanValue : QI := ⟨((1672895451581 : Rat) / 1099511627776), ((1672895451583 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d5fd17d2d35e4d6 : q11EdgeS001G013082P02AtanSeries.lo = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6fc748ef3410ffb : q11EdgeS001G013082P02AtanSeries.hi = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanSeries_exact : atser q11EdgeS001G013082P02AtanRatio = q11EdgeS001G013082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P02AtanRatio q11EdgeS001G013082P02AtanDown q11EdgeS001G013082P02AtanUp q11EdgeS001G013082P02AtanH0 q11EdgeS001G013082P02AtanP6 q11EdgeS001G013082P02AtanSeries
    q11EdgeS001G013082P02AtanDown_exact q11EdgeS001G013082P02AtanUp_exact q11EdgeS001G013082P02AtanH0_exact q11EdgeS001G013082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02AtanDown = N3.frac (54257351127) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P02AtanUp = N3.frac (6782168891) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G013082P02AtanH0 = N3.frac (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1aa355144291e040
  have hBridge7 : q11EdgeS001G013082P02AtanP6 = N3.frac (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_86628d68968dad44
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54257351127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54257351127 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (54257351127 : Int) * (141908630571063189550897618464634065022176007486821521673588510261521447999358853071931888911301145421339243993367790935531 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (7699586396845902001167609523063729097473552679807456126624332483372211801342684961999811084888824005562891719932881892041433287193437 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanH0) = N3.frac (7699586396845902001167609523063729097473552679807456126624332483372211801342684961999811084888824005562891719932881892041433287193437) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54257351127 : Int) * (650883181064465838289518804413918828476763887440247609507795342667784925789893995961652600865800298449778129608845992146247642721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) = N3.frac (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) / (13 : Rat)) = N3.frac (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((7699586396845902001167609523063729097473552679807456126624332483372211801342684961999811084888824005562891719932881892041433287193437 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanH0) - ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) / (13 : Rat))) = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((7699586396845902001167609523063729097473552679807456126624332483372211801342684961999811084888824005562891719932881892041433287193437 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35315197297673440610770822854955231322740264801519019780886835550781291629899916367000505192368510998851005753432472161145642686609342696567 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (121006974341507561783294487241626874128833259210410913017580467249536622650921121185723011733968684511187243000822659609309460608774392874473842772639805681041 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanH0) + ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) / (13 : Rat))) = N3.frac (121006974341507561783294487241626874128833259210410913017580467249536622650921121185723011733968684511187243000822659609309460608774392874473842772639805681041) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6782168891 : Int) * 1099511627776 - (54257351127 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082P02AtanUp - q11EdgeS001G013082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((121006974341507561783294487241626874128833259210410913017580467249536622650921121185723011733968684511187243000822659609309460608774392874473842772639805681041 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanH0) + ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P02AtanUp - q11EdgeS001G013082P02AtanDown)) = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P02AtanSeries.lo = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d5fd17d2d35e4d6
  have hBridge52 : q11EdgeS001G013082P02AtanSeries.hi = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6fc748ef3410ffb
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanH0) - ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) / (13 : Rat))) = q11EdgeS001G013082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanH0) + ((q11EdgeS001G013082P02AtanDown * q11EdgeS001G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P02AtanUp - q11EdgeS001G013082P02AtanDown)) = q11EdgeS001G013082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d4fe68e44481cb7 : q11EdgeS001G013082P02AtanShifted.lo = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fd3f2452d64cd4b : q11EdgeS001G013082P02AtanShifted.hi = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanShifted_exact : atanS q11EdgeS001G013082P02AtanReduced = q11EdgeS001G013082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P02AtanReduced q11EdgeS001G013082P02AtanRatio q11EdgeS001G013082P02AtanIndex q11EdgeS001G013082P02AtanSeries q11EdgeS001G013082P02AtanShifted
    q11EdgeS001G013082P02AtanIndex_exact q11EdgeS001G013082P02AtanRatio_exact q11EdgeS001G013082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02AtanSeries.lo = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d5fd17d2d35e4d6
  have hBridge5 : q11EdgeS001G013082P02AtanSeries.hi = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6fc748ef3410ffb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P02AtanSeries.lo) = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P02AtanSeries.hi) = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P02AtanShifted.lo = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d4fe68e44481cb7
  have hBridge17 : q11EdgeS001G013082P02AtanShifted.hi = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fd3f2452d64cd4b
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P02AtanSeries.lo) = q11EdgeS001G013082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P02AtanSeries.hi) = q11EdgeS001G013082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2da02ad6ead52df3 : q11EdgeS001G013082P02AtanPositive.lo = N3.frac (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a26fdbedeb455edc : q11EdgeS001G013082P02AtanPositive.hi = N3.frac (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P02AtanPositive_exact : atanP q11EdgeS001G013082P02AtanMagnitude = q11EdgeS001G013082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P02AtanMagnitude q11EdgeS001G013082P02AtanReduced q11EdgeS001G013082P02AtanShifted q11EdgeS001G013082P02AtanPositive
    q11EdgeS001G013082P02AtanReduced_exact q11EdgeS001G013082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02AtanMagnitude = N3.frac (148851872730015844109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (148851872730015844109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141506513098765844108 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P02AtanShifted.lo = N3.frac (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d4fe68e44481cb7
  have hBridge24 : q11EdgeS001G013082P02AtanShifted.hi = N3.frac (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fd3f2452d64cd4b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (121006974343739611996770421687064716148135373119021160689585921622400919877053261978979144152354703374877639760201935865061266344144638177084533896633803156881 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P02AtanShifted.hi) = N3.frac (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (121006974341507557898622784497548406944042745165335467516151339082444446753369210599780932444977884141131671840286449735698827731202455148453147245612109058671 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P02AtanShifted.lo) = N3.frac (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P02AtanPositive.lo = N3.frac (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da02ad6ead52df3
  have hBridge46 : q11EdgeS001G013082P02AtanPositive.hi = N3.frac (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a26fdbedeb455edc
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P02AtanShifted.hi) = q11EdgeS001G013082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P02AtanShifted.lo) = q11EdgeS001G013082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P02AtanValue_exact : atanI q11EdgeS001G013082P02AtanArgument = q11EdgeS001G013082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P02AtanArgument q11EdgeS001G013082P02AtanMagnitude q11EdgeS001G013082P02AtanPositive q11EdgeS001G013082P02AtanValue
    q11EdgeS001G013082P02AtanMagnitude_exact q11EdgeS001G013082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02AtanArgument = N3.frac (148851872730015844109) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (148851872730015844109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148851872730015844109 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P02AtanPositive.lo = N3.frac (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da02ad6ead52df3
  have hBridge10 : q11EdgeS001G013082P02AtanPositive.hi = N3.frac (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a26fdbedeb455edc
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1672895451581 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11991704447326635511794263759604656464781558442047335518259544408566069711995332417930507812971053149655523133199690063169334740571422179734627029711271349843059503964094464 rfl
  have hInt13 : (71220143314835789009165936107647851431225925299180198881419796216304538090542209472711208834135032678666991306511568978852815573137655170858373131093389068427459908116218739 : Int) * 1099511627776 < ((1672895451581 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34817781245588193229394348905030011411916422816368490971351522155208643576591513716900254507289376297602156449824418952262472028034738940927970914816805450156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P02AtanPositive.lo) = N3.frac (1672895451581) 1099511627776 := root129_rdn_cert (1672895451581 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1672895451583 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11991786172134812091161552991545420211000327611525000623866084500957132356688476682995963771847992099406416250798025756064173401616471657080781241887460818188546876477800447 rfl
  have hInt17 : (71220143314878362062724637870934437698117839202074098485250204277121543849647446571643329541603067984203548375862723995682961519059638032613224323654942786975757333874015373 : Int) * 1099511627776 ≤ (1672895451583 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34817699520780016650027059673089247665697653646890825865744982062817580931898369451834798548412437347851263332226083259367633366989689463581816702640615981811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G013082P02AtanPositive.hi) = N3.frac (1672895451583) 1099511627776 := root129_rup_cert (1672895451583 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P02AtanValue.lo = N3.frac (1672895451581) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082P02AtanValue.hi = N3.frac (1672895451583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672895451581 : Int) * 1099511627776 = (1672895451581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P02AtanPositive.lo) = q11EdgeS001G013082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672895451583 : Int) * 1099511627776 = (1672895451583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P02AtanPositive.hi) = q11EdgeS001G013082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P02 : EV := ⟨⟨((-587146200261 : Rat) / 1099511627776), ((-293573100129 : Rat) / 549755813888)⟩, ⟨((1416552225475 : Rat) / 2199023255552), ((1416552225477 : Rat) / 2199023255552)⟩, ⟨((1672895451581 : Rat) / 1099511627776), ((1672895451583 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082P02AtU_exact : edge q11EdgeS001G013082P02U q11EdgeS001G013082Y = q11EdgeS001G013082P02 := by
  refine q11Edge082_exact q11EdgeS001G013082P02U q11EdgeS001G013082Y q11EdgeS001G013082P02LogArgument q11EdgeS001G013082P02AtanArgument q11EdgeS001G013082P02LogValue q11EdgeS001G013082P02AtanValue q11EdgeS001G013082P02
    q11EdgeS001G013082P02LogArgument_exact q11EdgeS001G013082P02AtanArgument_exact q11EdgeS001G013082P02LogValue_exact q11EdgeS001G013082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P02U = N3.frac (148851872730015844109) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (148851872730015844109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148851872730015844109 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P02LogValue.lo = N3.frac (1416552225475) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082P02LogValue.hi = N3.frac (1416552225477) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416552225475 : Int) * (2199023255552 : Int) = (1416552225475 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) = N3.frac (1416552225475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416552225477 : Int) * (2199023255552 : Int) = (1416552225477 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) = N3.frac (1416552225477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P02AtanValue.lo = N3.frac (1672895451581) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082P02AtanValue.hi = N3.frac (1672895451583) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416552225475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782471030077 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782471030077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148851872730015844109 : Int) * (-782471030077 : Int) * (172088289437669314886012764160000 : Int) = (-116472278183946003656499882266393 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116472278183946003656499882266393) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1672895451581 : Int) * (1075551808985433218037579776 : Int) = (153600233966810204868828125 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.lo) = N3.frac (153600233966810204868828125) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116472278183946003656499882266393 : Int) * 1075551808985433218037579776 + (153600233966810204868828125 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-91896240749256370877487382266393 : Int) * 172088289437669314886012764160000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.lo)) = N3.frac (-91896240749256370877487382266393) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416552225477 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782471030075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782471030075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6883531577506772595440510566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148851872730015844109 : Int) * (-782471030075 : Int) * (6883531577506772595440510566400 : Int) = (-4658891127345931996441594023127 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4658891127345931996441594023127) (6883531577506772595440510566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1672895451583 : Int) * (1075551808985433218037579776 : Int) = (153600233966993838859609375 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.hi) = N3.frac (153600233966993838859609375) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6883531577506772595440510566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6883531577506772595440510566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4658891127345931996441594023127 : Int) * 1075551808985433218037579776 + (153600233966993838859609375 : Int) * 6883531577506772595440510566400) * (6883531577506772595440510566400 : Int) = (-3675849629957171427740094023127 : Int) * 6883531577506772595440510566400 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.hi)) = N3.frac (-3675849629957171427740094023127) (6883531577506772595440510566400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-587146200261 : Int) * 172088289437669314886012764160000 ≤ (-91896240749256370877487382266393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32664430113005664666599955628032 rfl
  have hInt80 : (-91896240749256370877487382266393 : Int) * 1099511627776 < ((-587146200261 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139423859324663650219412808531967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.lo))) = N3.frac (-587146200261) 1099511627776 := root129_rdn_cert (-587146200261 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6883531577506772595440510566400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-587146200258 : Int)-1) * 6883531577506772595440510566400 < (-3675849629957171427740094023127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924872572098466913043557122047 rfl
  have hInt84 : (-3675849629957171427740094023127 : Int) * 1099511627776 ≤ (-587146200258 : Int) * 6883531577506772595440510566400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4958659005408305682396953444352 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.hi))) = N3.frac (-587146200258) 1099511627776 := root129_rup_cert (-587146200258 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P02.g.lo = N3.frac (-587146200261) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-587146200261 : Int) * 1099511627776 = (-587146200261 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.lo))) = q11EdgeS001G013082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P02.g.hi = N3.frac (-293573100129) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-587146200258 : Int) * 549755813888 = (-293573100129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P02AtanValue.hi))) = q11EdgeS001G013082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P02.l.lo = N3.frac (1416552225475) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416552225475 : Int) * 2199023255552 = (1416552225475 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.lo) = q11EdgeS001G013082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P02.l.hi = N3.frac (1416552225477) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416552225477 : Int) * 2199023255552 = (1416552225477 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P02LogValue.hi) = q11EdgeS001G013082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P02.a.lo = N3.frac (1672895451581) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672895451581 : Int) * 1099511627776 = (1672895451581 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082P02AtanValue.lo = q11EdgeS001G013082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P02.a.hi = N3.frac (1672895451583) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672895451583 : Int) * 1099511627776 = (1672895451583 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082P02AtanValue.hi = q11EdgeS001G013082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P02_exact : edge (q11EdgeS001G013082X - pinnedEdge 2) q11EdgeS001G013082Y = q11EdgeS001G013082P02 := by
  rw [q11EdgeS001G013082P02U_exact]
  exact q11EdgeS001G013082P02AtU_exact

end Li2Lean.P0.Q11Data
end
