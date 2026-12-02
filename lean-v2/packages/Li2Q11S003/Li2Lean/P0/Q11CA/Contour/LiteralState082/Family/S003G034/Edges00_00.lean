/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G034.Coordinates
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
def q11EdgeS003G034082P00U : Rat := ((2672395476116984999079 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082P00LogArgument : Rat := ((7520140964375346300711478023217513630848241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082P00AtanArgument : Rat := ((2672395476116984999079 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082P00U_exact : q11EdgeS003G034082X - pinnedEdge 0 = q11EdgeS003G034082P00U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2999328586988433650329 : Int) * 32 - (8 : Int) * 1307732443485794605000) * (1307732443485794605000 : Int) = (2672395476116984999079 : Int) * 1307732443485794605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G034082X - pinnedEdge 0) = N3.frac (2672395476116984999079) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082P00U = N3.frac (2672395476116984999079) (1307732443485794605000) := rfl
  have hInt9 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2672395476116984999079 : Int) * 1307732443485794605000 = (2672395476116984999079 : Int) * 1307732443485794605000 := rfl
  have hBridge12 : (q11EdgeS003G034082X - pinnedEdge 0) = q11EdgeS003G034082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G034082P00LogArgument_exact : q11EdgeS003G034082P00U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082P00LogArgument := by
  have hBridge1 : q11EdgeS003G034082P00U = N3.frac (2672395476116984999079) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2672395476116984999079 : Int) * (2672395476116984999079 : Int) * (1710164143745326980421736428247106025000000 : Int) = (7141697580770526940610853023217513630848241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082P00U * q11EdgeS003G034082P00U) = N3.frac (7141697580770526940610853023217513630848241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00U ^ 2) = (q11EdgeS003G034082P00U * q11EdgeS003G034082P00U) := pow_two q11EdgeS003G034082P00U
  have hBridge8 : (q11EdgeS003G034082P00U ^ 2) = N3.frac (7141697580770526940610853023217513630848241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt10 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123035504405000000 : Int) * (123035504405000000 : Int) * (68406565749813079216869457129884241 : Int) = (15137735344192774404025000000000000 : Int) * 261546488697158921 * 261546488697158921 := rfl
  have hBridge14 : (q11EdgeS003G034082Y * q11EdgeS003G034082Y) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G034082Y ^ 2) = (q11EdgeS003G034082Y * q11EdgeS003G034082Y) := pow_two q11EdgeS003G034082Y
  have hBridge16 : (q11EdgeS003G034082Y ^ 2) = N3.frac (15137735344192774404025000000000000) (68406565749813079216869457129884241) := hBridge15.trans hBridge14
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68406565749813079216869457129884241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7141697580770526940610853023217513630848241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (7520140964375346300711478023217513630848241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082P00U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (7520140964375346300711478023217513630848241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082P00LogArgument = N3.frac (7520140964375346300711478023217513630848241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7520140964375346300711478023217513630848241 : Int) * 1710164143745326980421736428247106025000000 = (7520140964375346300711478023217513630848241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082P00U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082P00AtanArgument_exact : q11EdgeS003G034082P00U / q11EdgeS003G034082Y = q11EdgeS003G034082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G034082P00U = N3.frac (2672395476116984999079) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2672395476116984999079 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (2672395476116984999079 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082P00U / q11EdgeS003G034082Y) = N3.frac (2672395476116984999079) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082P00AtanArgument = N3.frac (2672395476116984999079) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2672395476116984999079 : Int) * 615177522025000000000 = (2672395476116984999079 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082P00U / q11EdgeS003G034082Y) = q11EdgeS003G034082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082P00LogK : Int := 2
def q11EdgeS003G034082P00LogDown : Rat := ((604363217347 : Rat) / 549755813888)
def q11EdgeS003G034082P00LogUp : Rat := ((1208726434695 : Rat) / 1099511627776)
def q11EdgeS003G034082P00LogY : Rat := ((54607403459 : Rat) / 1154119031235)
theorem q11EdgeS003G034082P00LogK_exact : logRed q11EdgeS003G034082P00LogArgument = q11EdgeS003G034082P00LogK := by
  have hBridge1 : q11EdgeS003G034082P00LogArgument = N3.frac (7520140964375346300711478023217513630848241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-385080967939909894033561486761907898614639 : Int) * 7520140964375346300711478023217513630848241 + (1693324685935802143840884391448008968760574 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082P00LogArgument.num = (7520140964375346300711478023217513630848241 : Int) ∧ q11EdgeS003G034082P00LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (-385080967939909894033561486761907898614639) (1693324685935802143840884391448008968760574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7520140964375346300711478023217513630848241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7520140964375346300711478023217513630848241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7520140964375346300711478023217513630848241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1710164143745326980421736428247106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1710164143745326980421736428247106025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1710164143745326980421736428247106025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6840656574981307921686945712988424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7520140964375346300711478023217513630848241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (7520140964375346300711478023217513630848241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082P00LogArgument / pow2z (2 : Int)) = N3.frac (7520140964375346300711478023217513630848241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6840656574981307921686945712988424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840656574981307921686945712988424099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7520140964375346300711478023217513630848241 : Int) * 3 ≤ (4 : Int) * 6840656574981307921686945712988424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4802203406799192784613348782301155507455277 rfl
  have hBridge42 : (q11EdgeS003G034082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6840656574981307921686945712988424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840656574981307921686945712988424099999999 rfl
  have hInt45 : (2 : Int) * 6840656574981307921686945712988424100000000 ≤ (7520140964375346300711478023217513630848241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8879109743163423058760542643675692692544723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G034082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G034082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7520140964375346300711478023217513630848241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G034082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G034082P00LogDown_exact : rdn (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK) = q11EdgeS003G034082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogArgument = N3.frac (7520140964375346300711478023217513630848241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6840656574981307921686945712988424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7520140964375346300711478023217513630848241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (7520140964375346300711478023217513630848241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK) = N3.frac (7520140964375346300711478023217513630848241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6840656574981307921686945712988424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1208726434694 : Int) * 6840656574981307921686945712988424100000000 ≤ (7520140964375346300711478023217513630848241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2089834265336334571913462678791704136342016 rfl
  have hInt18 : (7520140964375346300711478023217513630848241 : Int) * 1099511627776 < ((1208726434694 : Int)+1) * 6840656574981307921686945712988424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4750822309644973349773483034196719963657983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK)) = N3.frac (1208726434694) 1099511627776 := root129_rdn_cert (1208726434694 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P00LogDown = N3.frac (604363217347) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1208726434694 : Int) * 549755813888 = (604363217347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK)) = q11EdgeS003G034082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P00LogUp_exact : rup (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK) = q11EdgeS003G034082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G034082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G034082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogArgument = N3.frac (7520140964375346300711478023217513630848241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6840656574981307921686945712988424100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7520140964375346300711478023217513630848241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (7520140964375346300711478023217513630848241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK) = N3.frac (7520140964375346300711478023217513630848241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6840656574981307921686945712988424100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1208726434695 : Int)-1) * 6840656574981307921686945712988424100000000 < (7520140964375346300711478023217513630848241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089834265336334571913462678791704136342015 rfl
  have hInt18 : (7520140964375346300711478023217513630848241 : Int) * 1099511627776 ≤ (1208726434695 : Int) * 6840656574981307921686945712988424100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4750822309644973349773483034196719963657984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK)) = N3.frac (1208726434695) 1099511627776 := root129_rup_cert (1208726434695 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082P00LogUp = N3.frac (1208726434695) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1208726434695 : Int) * 1099511627776 = (1208726434695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082P00LogArgument / pow2z q11EdgeS003G034082P00LogK)) = q11EdgeS003G034082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082P00LogY_exact : logCoordinate q11EdgeS003G034082P00LogDown = q11EdgeS003G034082P00LogY := by
  have hBridge1 : q11EdgeS003G034082P00LogDown = N3.frac (604363217347) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((604363217347 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (54607403459 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082P00LogDown - (1 : Rat)) = N3.frac (54607403459) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((604363217347 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1154119031235 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082P00LogDown + (1 : Rat)) = N3.frac (1154119031235) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54607403459 : Int) * 549755813888 * (1154119031235 : Int) = (54607403459 : Int) * 549755813888 * (1154119031235 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082P00LogDown - (1 : Rat)) / (q11EdgeS003G034082P00LogDown + (1 : Rat))) = N3.frac (54607403459) (1154119031235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082P00LogDown = ((q11EdgeS003G034082P00LogDown - (1 : Rat)) / (q11EdgeS003G034082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082P00LogDown = N3.frac (54607403459) (1154119031235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt23 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54607403459 : Int) * 1154119031235 = (54607403459 : Int) * 1154119031235 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082P00LogDown = q11EdgeS003G034082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082P00LogH0 : Rat := ((46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676 : Rat) / 46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875)
def q11EdgeS003G034082P00LogH1 : Rat := ((11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521 : Rat) / 34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875)
def q11EdgeS003G034082P00LogH2 : Rat := ((5207405869561715153313570438066645917531948395619794830360268961628810016 : Rat) / 25995387782455281702631182436993653324024588631909248813309380225515921875)
def q11EdgeS003G034082P00LogH3 : Rat := ((19550237116712975512557908448301469792559143265127 : Rat) / 136613348164159232394126002035353847497808035148125)
def q11EdgeS003G034082P00LogH4 : Rat := ((1630970648606641112039956 : Rat) / 14651898120846963961877475)
def q11EdgeS003G034082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P00LogP1 : Rat := ((2981968512534005164681 : Rat) / 1331990738258814905625225)
def q11EdgeS003G034082P00LogP2 : Rat := ((8892136209744267316933394565249981929831761 : Rat) / 1774199326807262758365272753705894123348156300625)
def q11EdgeS003G034082P00LogP3 : Rat := ((26516070186620879372656477620322078908051971759881715719429233241 : Rat) / 2363217071132298336602834766999423029456780784719022619391761838683265625)
def q11EdgeS003G034082P00LogP4 : Rat := ((79070086372645144397711367148941588902271805787035070956415797128800341480185764361121 : Rat) / 3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625)
def q11EdgeS003G034082P00LogP5 : Rat := ((235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401 : Rat) / 4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625)
def q11EdgeS003G034082P00LogP6 : Rat := ((703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081 : Rat) / 5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625)
theorem q11EdgeS003G034082P00LogH6_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 6 0 = q11EdgeS003G034082P00LogH6 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082P00LogH5_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 5 1 = q11EdgeS003G034082P00LogH5 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981968512534005164681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1331990738258814905625225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH6)) = q11EdgeS003G034082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 5 0 q11EdgeS003G034082P00LogH6 q11EdgeS003G034082P00LogH5 q11EdgeS003G034082P00LogH6_exact hBridge32
theorem q11EdgeS003G034082P00LogH4_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 4 2 = q11EdgeS003G034082P00LogH4 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH4 = N3.frac (1630970648606641112039956) (14651898120846963961877475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14651898120846963961877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981968512534005164681 : Int) * (1 : Int) * (14651898120846963961877475 : Int) = (2981968512534005164681 : Int) * 1331990738258814905625225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH5) = N3.frac (2981968512534005164681) (14651898120846963961877475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14651898120846963961877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14651898120846963961877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14651898120846963961877475 + (2981968512534005164681 : Int) * 9) * (14651898120846963961877475 : Int) = (1630970648606641112039956 : Int) * 9 * 14651898120846963961877475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH5)) = N3.frac (1630970648606641112039956) (14651898120846963961877475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14651898120846963961877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14651898120846963961877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1630970648606641112039956 : Int) * 14651898120846963961877475 = (1630970648606641112039956 : Int) * 14651898120846963961877475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH5)) = q11EdgeS003G034082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 4 1 q11EdgeS003G034082P00LogH5 q11EdgeS003G034082P00LogH4 q11EdgeS003G034082P00LogH5_exact hBridge32
theorem q11EdgeS003G034082P00LogH3_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 3 3 = q11EdgeS003G034082P00LogH3 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH3 = N3.frac (19550237116712975512557908448301469792559143265127) (136613348164159232394126002035353847497808035148125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P00LogH4 = N3.frac (1630970648606641112039956) (14651898120846963961877475) := rfl
  have hInt19 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14651898120846963961877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19516192594879890342018000290764835356829719306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981968512534005164681 : Int) * (1630970648606641112039956 : Int) * (19516192594879890342018000290764835356829719306875 : Int) = (4863503119012167219986879648090633675631994036 : Int) * 1331990738258814905625225 * 14651898120846963961877475 := rfl
  have hBridge23 : ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH4) = N3.frac (4863503119012167219986879648090633675631994036) (19516192594879890342018000290764835356829719306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19516192594879890342018000290764835356829719306875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136613348164159232394126002035353847497808035148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19516192594879890342018000290764835356829719306875 + (4863503119012167219986879648090633675631994036 : Int) * 7) * (136613348164159232394126002035353847497808035148125 : Int) = (19550237116712975512557908448301469792559143265127 : Int) * 7 * 19516192594879890342018000290764835356829719306875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH4)) = N3.frac (19550237116712975512557908448301469792559143265127) (136613348164159232394126002035353847497808035148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136613348164159232394126002035353847497808035148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136613348164159232394126002035353847497808035148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19550237116712975512557908448301469792559143265127 : Int) * 136613348164159232394126002035353847497808035148125 = (19550237116712975512557908448301469792559143265127 : Int) * 136613348164159232394126002035353847497808035148125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH4)) = q11EdgeS003G034082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 3 2 q11EdgeS003G034082P00LogH4 q11EdgeS003G034082P00LogH3 q11EdgeS003G034082P00LogH4_exact hBridge32
theorem q11EdgeS003G034082P00LogH2_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 2 4 = q11EdgeS003G034082P00LogH2 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH2 = N3.frac (5207405869561715153313570438066645917531948395619794830360268961628810016) (25995387782455281702631182436993653324024588631909248813309380225515921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P00LogH3 = N3.frac (19550237116712975512557908448301469792559143265127) (136613348164159232394126002035353847497808035148125) := rfl
  have hInt19 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136613348164159232394126002035353847497808035148125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981968512534005164681 : Int) * (19550237116712975512557908448301469792559143265127 : Int) * (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) = (8328313070658812787333950667915252727030669237945067698392916525625641 : Int) * 1331990738258814905625225 * 136613348164159232394126002035353847497808035148125 := rfl
  have hBridge23 : ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH3) = N3.frac (8328313070658812787333950667915252727030669237945067698392916525625641) (25995387782455281702631182436993653324024588631909248813309380225515921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25995387782455281702631182436993653324024588631909248813309380225515921875 + (8328313070658812787333950667915252727030669237945067698392916525625641 : Int) * 5) * (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) = (5207405869561715153313570438066645917531948395619794830360268961628810016 : Int) * 5 * 25995387782455281702631182436993653324024588631909248813309380225515921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH3)) = N3.frac (5207405869561715153313570438066645917531948395619794830360268961628810016) (25995387782455281702631182436993653324024588631909248813309380225515921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5207405869561715153313570438066645917531948395619794830360268961628810016 : Int) * 25995387782455281702631182436993653324024588631909248813309380225515921875 = (5207405869561715153313570438066645917531948395619794830360268961628810016 : Int) * 25995387782455281702631182436993653324024588631909248813309380225515921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH3)) = q11EdgeS003G034082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 2 3 q11EdgeS003G034082P00LogH3 q11EdgeS003G034082P00LogH2 q11EdgeS003G034082P00LogH3_exact hBridge32
theorem q11EdgeS003G034082P00LogH1_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 1 5 = q11EdgeS003G034082P00LogH1 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH1 = N3.frac (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521) (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P00LogH2 = N3.frac (5207405869561715153313570438066645917531948395619794830360268961628810016) (25995387782455281702631182436993653324024588631909248813309380225515921875) := rfl
  have hInt19 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25995387782455281702631182436993653324024588631909248813309380225515921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981968512534005164681 : Int) * (5207405869561715153313570438066645917531948395619794830360268961628810016 : Int) * (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) = (15528320335017795456830429214346810628145491434192111356116445936878015585156261754588142244896 : Int) * 1331990738258814905625225 * 25995387782455281702631182436993653324024588631909248813309380225515921875 := rfl
  have hBridge23 : ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH2) = N3.frac (15528320335017795456830429214346810628145491434192111356116445936878015585156261754588142244896) (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 + (15528320335017795456830429214346810628145491434192111356116445936878015585156261754588142244896 : Int) * 3) * (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) = (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521 : Int) * 3 * 34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH2)) = N3.frac (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521) (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521 : Int) * 34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 = (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521 : Int) * 34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH2)) = q11EdgeS003G034082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 1 4 q11EdgeS003G034082P00LogH2 q11EdgeS003G034082P00LogH1 q11EdgeS003G034082P00LogH2_exact hBridge32
theorem q11EdgeS003G034082P00LogH0_exact : hsum (q11EdgeS003G034082P00LogY ^ 2) 0 6 = q11EdgeS003G034082P00LogH0 := by
  have hBridge1 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt2 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge6 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge8 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082P00LogH0 = N3.frac (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676) (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082P00LogH1 = N3.frac (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521) (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875) := rfl
  have hInt19 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2981968512534005164681 : Int) * (11557400241560613783021129083535728819754621108698500677959626851447227774588067227609167852010521 : Int) * (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) = (34463803607086655459641011901436597405435259186769882534447561334396955537389836634619493564034982303433001303549608801 : Int) * 1331990738258814905625225 * 34625615763676787962692895962964146027379426851792925699810531216531049277008732897563739129296875 := rfl
  have hBridge23 : ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH1) = N3.frac (34463803607086655459641011901436597405435259186769882534447561334396955537389836634619493564034982303433001303549608801) (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 + (34463803607086655459641011901436597405435259186769882534447561334396955537389836634619493564034982303433001303549608801 : Int) * 1) * (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) = (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676 : Int) * 1 * 46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH1)) = N3.frac (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676) (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676 : Int) * 46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 = (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676 : Int) * 46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082P00LogY ^ 2) * q11EdgeS003G034082P00LogH1)) = q11EdgeS003G034082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 0 5 q11EdgeS003G034082P00LogH1 q11EdgeS003G034082P00LogH0 q11EdgeS003G034082P00LogH1_exact hBridge32
theorem q11EdgeS003G034082P00LogP0_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P00LogP0 := by
  have hBridge1 : q11EdgeS003G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082P00LogP1_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P00LogP1 := by
  have hBridge1 : q11EdgeS003G034082P00LogP1 = N3.frac (2981968512534005164681) (1331990738258814905625225) := rfl
  have hBridge2 : q11EdgeS003G034082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt4 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge8 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge10 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2981968512534005164681 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1 * 1331990738258814905625225 := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogP0 * (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2981968512534005164681 : Int) * 1331990738258814905625225 = (2981968512534005164681 : Int) * 1331990738258814905625225 := rfl
  have hBridge19 : (q11EdgeS003G034082P00LogP0 * (q11EdgeS003G034082P00LogY ^ 2)) = q11EdgeS003G034082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 0 q11EdgeS003G034082P00LogP0 q11EdgeS003G034082P00LogP1 q11EdgeS003G034082P00LogP0_exact hBridge19
theorem q11EdgeS003G034082P00LogP2_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P00LogP2 := by
  have hBridge1 : q11EdgeS003G034082P00LogP2 = N3.frac (8892136209744267316933394565249981929831761) (1774199326807262758365272753705894123348156300625) := rfl
  have hBridge2 : q11EdgeS003G034082P00LogP1 = N3.frac (2981968512534005164681) (1331990738258814905625225) := rfl
  have hBridge3 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt4 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge8 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge10 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge9.trans hBridge8
  have hInt11 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1774199326807262758365272753705894123348156300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2981968512534005164681 : Int) * (2981968512534005164681 : Int) * (1774199326807262758365272753705894123348156300625 : Int) = (8892136209744267316933394565249981929831761 : Int) * 1331990738258814905625225 * 1331990738258814905625225 := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogP1 * (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (8892136209744267316933394565249981929831761) (1774199326807262758365272753705894123348156300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1774199326807262758365272753705894123348156300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1774199326807262758365272753705894123348156300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8892136209744267316933394565249981929831761 : Int) * 1774199326807262758365272753705894123348156300625 = (8892136209744267316933394565249981929831761 : Int) * 1774199326807262758365272753705894123348156300625 := rfl
  have hBridge19 : (q11EdgeS003G034082P00LogP1 * (q11EdgeS003G034082P00LogY ^ 2)) = q11EdgeS003G034082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 1 q11EdgeS003G034082P00LogP1 q11EdgeS003G034082P00LogP2 q11EdgeS003G034082P00LogP1_exact hBridge19
theorem q11EdgeS003G034082P00LogP3_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P00LogP3 := by
  have hBridge1 : q11EdgeS003G034082P00LogP3 = N3.frac (26516070186620879372656477620322078908051971759881715719429233241) (2363217071132298336602834766999423029456780784719022619391761838683265625) := rfl
  have hBridge2 : q11EdgeS003G034082P00LogP2 = N3.frac (8892136209744267316933394565249981929831761) (1774199326807262758365272753705894123348156300625) := rfl
  have hBridge3 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt4 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge8 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge10 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge9.trans hBridge8
  have hInt11 : (1774199326807262758365272753705894123348156300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2363217071132298336602834766999423029456780784719022619391761838683265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8892136209744267316933394565249981929831761 : Int) * (2981968512534005164681 : Int) * (2363217071132298336602834766999423029456780784719022619391761838683265625 : Int) = (26516070186620879372656477620322078908051971759881715719429233241 : Int) * 1774199326807262758365272753705894123348156300625 * 1331990738258814905625225 := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogP2 * (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (26516070186620879372656477620322078908051971759881715719429233241) (2363217071132298336602834766999423029456780784719022619391761838683265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2363217071132298336602834766999423029456780784719022619391761838683265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363217071132298336602834766999423029456780784719022619391761838683265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26516070186620879372656477620322078908051971759881715719429233241 : Int) * 2363217071132298336602834766999423029456780784719022619391761838683265625 = (26516070186620879372656477620322078908051971759881715719429233241 : Int) * 2363217071132298336602834766999423029456780784719022619391761838683265625 := rfl
  have hBridge19 : (q11EdgeS003G034082P00LogP2 * (q11EdgeS003G034082P00LogY ^ 2)) = q11EdgeS003G034082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 2 q11EdgeS003G034082P00LogP2 q11EdgeS003G034082P00LogP3 q11EdgeS003G034082P00LogP2_exact hBridge19
theorem q11EdgeS003G034082P00LogP4_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P00LogP4 := by
  have hBridge1 : q11EdgeS003G034082P00LogP4 = N3.frac (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121) (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625) := rfl
  have hBridge2 : q11EdgeS003G034082P00LogP3 = N3.frac (26516070186620879372656477620322078908051971759881715719429233241) (2363217071132298336602834766999423029456780784719022619391761838683265625) := rfl
  have hBridge3 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt4 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge8 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge10 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge9.trans hBridge8
  have hInt11 : (2363217071132298336602834766999423029456780784719022619391761838683265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26516070186620879372656477620322078908051971759881715719429233241 : Int) * (2981968512534005164681 : Int) * (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 : Int) = (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121 : Int) * 2363217071132298336602834766999423029456780784719022619391761838683265625 * 1331990738258814905625225 := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogP3 * (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121) (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121 : Int) * 3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 = (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121 : Int) * 3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 := rfl
  have hBridge19 : (q11EdgeS003G034082P00LogP3 * (q11EdgeS003G034082P00LogY ^ 2)) = q11EdgeS003G034082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 3 q11EdgeS003G034082P00LogP3 q11EdgeS003G034082P00LogP4 q11EdgeS003G034082P00LogP3_exact hBridge19
theorem q11EdgeS003G034082P00LogP5_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P00LogP5 := by
  have hBridge1 : q11EdgeS003G034082P00LogP5 = N3.frac (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401) (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625) := rfl
  have hBridge2 : q11EdgeS003G034082P00LogP4 = N3.frac (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121) (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625) := rfl
  have hBridge3 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt4 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge8 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge10 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge9.trans hBridge8
  have hInt11 : (3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79070086372645144397711367148941588902271805787035070956415797128800341480185764361121 : Int) * (2981968512534005164681 : Int) * (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 : Int) = (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401 : Int) * 3147783251243344360244808723905831457034493350162993245437321019684640843364430263414885375390625 * 1331990738258814905625225 := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogP4 * (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401) (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401 : Int) * 4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 = (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401 : Int) * 4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 := rfl
  have hBridge19 : (q11EdgeS003G034082P00LogP4 * (q11EdgeS003G034082P00LogY ^ 2)) = q11EdgeS003G034082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 4 q11EdgeS003G034082P00LogP4 q11EdgeS003G034082P00LogP5 q11EdgeS003G034082P00LogP4_exact hBridge19
theorem q11EdgeS003G034082P00LogP6_exact : (q11EdgeS003G034082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P00LogP6 := by
  have hBridge1 : q11EdgeS003G034082P00LogP6 = N3.frac (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081) (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625) := rfl
  have hBridge2 : q11EdgeS003G034082P00LogP5 = N3.frac (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401) (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625) := rfl
  have hBridge3 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hInt4 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge8 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge10 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge9.trans hBridge8
  have hInt11 : (4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235784507846571953238433765970289915407699376758925417096046543298265964548036334555610253418084280358767401 : Int) * (2981968512534005164681 : Int) * (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 : Int) = (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081 : Int) * 4192818136702354897089830718561832609213909620842115244149030293941816659260662353882342041649340077492435656094228515625 * 1331990738258814905625225 := rfl
  have hBridge15 : (q11EdgeS003G034082P00LogP5 * (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081) (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081 : Int) * 5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 = (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081 : Int) * 5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 := rfl
  have hBridge19 : (q11EdgeS003G034082P00LogP5 * (q11EdgeS003G034082P00LogY ^ 2)) = q11EdgeS003G034082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00LogY ^ 2) 5 q11EdgeS003G034082P00LogP5 q11EdgeS003G034082P00LogP6 q11EdgeS003G034082P00LogP5_exact hBridge19
def q11EdgeS003G034082P00LogPositive : QI := ⟨((1628371802231 : Rat) / 1099511627776), ((1628371802233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P00LogPositive_exact : logPos q11EdgeS003G034082P00LogArgument q11EdgeS003G034082P00LogK = q11EdgeS003G034082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082P00LogArgument q11EdgeS003G034082P00LogK q11EdgeS003G034082P00LogDown q11EdgeS003G034082P00LogUp q11EdgeS003G034082P00LogY q11EdgeS003G034082P00LogH0 q11EdgeS003G034082P00LogP6 q11EdgeS003G034082P00LogPositive
    q11EdgeS003G034082P00LogDown_exact q11EdgeS003G034082P00LogUp_exact q11EdgeS003G034082P00LogY_exact q11EdgeS003G034082P00LogH0_exact q11EdgeS003G034082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P00LogDown = N3.frac (604363217347) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P00LogUp = N3.frac (1208726434695) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P00LogY = N3.frac (54607403459) (1154119031235) := rfl
  have hBridge7 : q11EdgeS003G034082P00LogH0 = N3.frac (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676) (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875) := rfl
  have hBridge8 : q11EdgeS003G034082P00LogP6 = N3.frac (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081) (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (604363217347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604363217346 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1154119031235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154119031234 rfl
  have hInt15 : (0 : Int) * 1154119031235 ≤ (54607403459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54607403459 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G034082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54607403459 : Int) * (46155463307332990523447778916081595298758441088450037568173780794694380207404675729340381951706775834720225218340063280676 : Int) * (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) = (2520430006660603126774936462987901377843659834298874306448972865681301666585691226835155321178013761670638838885242201831465490258284 : Int) * 1154119031235 * 46120999503725903867988137904180158701353005829263267685639333233359983251867285892705762458142740852416792217036513671875 := rfl
  have hBridge21 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0) = N3.frac (2520430006660603126774936462987901377843659834298874306448972865681301666585691226835155321178013761670638838885242201831465490258284) (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2520430006660603126774936462987901377843659834298874306448972865681301666585691226835155321178013761670638838885242201831465490258284 : Int) * (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) = (5040860013321206253549872925975802755687319668597748612897945731362603333171382453670310642356027523341277677770484403662930980516568 : Int) * 1 * 53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) = N3.frac (5040860013321206253549872925975802755687319668597748612897945731362603333171382453670310642356027523341277677770484403662930980516568) (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6445518108823129786700855284962913179839935553550105161440710302268803730937947335567192546046842996035435603455422904386596163549054581073190627352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54607403459 : Int) * (703101978141804636641183110891387309712378863887742273678368303194844677631583974376938739206607959721000692190598271733179364081 : Int) * (6445518108823129786700855284962913179839935553550105161440710302268803730937947335567192546046842996035435603455422904386596163549054581073190627352294921875 : Int) = (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * 1154119031235 * 5584794925291118416066949386598564870202952930123211201827721762816411885921055002840295959368313583925193857437571660568836788651289414306640625 := rfl
  have hBridge31 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) = N3.frac (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179) (6445518108823129786700855284962913179839935553550105161440710302268803730937947335567192546046842996035435603455422904386596163549054581073190627352294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1154119031235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54607403459 : Int) * (54607403459 : Int) * (1331990738258814905625225 : Int) = (2981968512534005164681 : Int) * 1154119031235 * 1154119031235 := rfl
  have hBridge36 : (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) = N3.frac (2981968512534005164681) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G034082P00LogY ^ 2) = (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogY) := pow_two q11EdgeS003G034082P00LogY
  have hBridge38 : (q11EdgeS003G034082P00LogY ^ 2) = N3.frac (2981968512534005164681) (1331990738258814905625225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1331990738258814905625225 - (2981968512534005164681 : Int) * 1) * (1331990738258814905625225 : Int) = (1329008769746280900460544 : Int) * 1 * 1331990738258814905625225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2)) = N3.frac (1329008769746280900460544) (1331990738258814905625225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6445518108823129786700855284962913179839935553550105161440710302268803730937947335567192546046842996035435603455422904386596163549054581073190627352294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1331990738258814905625225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6431088329774813566008181911246060489289868669698736780661927952785256936326474152907141224223832460256544546664199712251357754806687071971206758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1329008769746280900460544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * 1331990738258814905625225 * (6431088329774813566008181911246060489289868669698736780661927952785256936326474152907141224223832460256544546664199712251357754806687071971206758400000000000 : Int) = (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * 6445518108823129786700855284962913179839935553550105161440710302268803730937947335567192546046842996035435603455422904386596163549054581073190627352294921875 * (1329008769746280900460544 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))) = N3.frac (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179) (6431088329774813566008181911246060489289868669698736780661927952785256936326474152907141224223832460256544546664199712251357754806687071971206758400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6431088329774813566008181911246060489289868669698736780661927952785256936326474152907141224223832460256544546664199712251357754806687071971206758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * (3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 : Int) = (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * 1 * 6431088329774813566008181911246060489289868669698736780661927952785256936326474152907141224223832460256544546664199712251357754806687071971206758400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2)))) = N3.frac (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179) (3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G034082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G034082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G034082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G034082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1208726434695 : Int) * 549755813888 - (604363217347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G034082P00LogUp - q11EdgeS003G034082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1208726434694 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (604363217347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1208726434694 : Int) = (1 : Int) * 1099511627776 * (604363217347 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G034082P00LogUp - q11EdgeS003G034082P00LogDown) / q11EdgeS003G034082P00LogDown) = N3.frac (1) (1208726434694) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11790328604587158204348333503951110897031425894447684097880201246772971049931869280329758911077026177136998335551032805794155883812259631947212390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5040860013321206253549872925975802755687319668597748612897945731362603333171382453670310642356027523341277677770484403662930980516568 : Int) * 3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 - (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * 53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625) * (11790328604587158204348333503951110897031425894447684097880201246772971049931869280329758911077026177136998335551032805794155883812259631947212390400000000000 : Int) = (1116557860794539438296950578797635125959494010548344682010147637954200420026987114604782169003196997973570466738925176151799042272500782513770605231564609509 : Int) * 53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 * 3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) = N3.frac (1116557860794539438296950578797635125959494010548344682010147637954200420026987114604782169003196997973570466738925176151799042272500782513770605231564609509) (11790328604587158204348333503951110897031425894447684097880201246772971049931869280329758911077026177136998335551032805794155883812259631947212390400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G034082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11790328604587158204348333503951110897031425894447684097880201246772971049931869280329758911077026177136998335551032805794155883812259631947212390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (115139927779171466839339194374522567353822518500465665018361340300517295409490910940720301865986583761103499370615554744083553552854097968234496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1116557860794539438296950578797635125959494010548344682010147637954200420026987114604782169003196997973570466738925176151799042272500782513770605231564609509 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11790328604587158204348333503951110897031425894447684097880201246772971049931869280329758911077026177136998335551032805794155883812259631947212390400000000000) * (115139927779171466839339194374522567353822518500465665018361340300517295409490910940720301865986583761103499370615554744083553552854097968234496000000000000000000000 : Int) = (170521717979338529127540010578918098785987555052123133402749877842126347547225163835899938373788162533428017867158982572233269299129923658994537129516049939602425789 : Int) * 11790328604587158204348333503951110897031425894447684097880201246772971049931869280329758911077026177136998335551032805794155883812259631947212390400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogK : Rat) * L2.lo)) = N3.frac (170521717979338529127540010578918098785987555052123133402749877842126347547225163835899938373788162533428017867158982572233269299129923658994537129516049939602425789) (115139927779171466839339194374522567353822518500465665018361340300517295409490910940720301865986583761103499370615554744083553552854097968234496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5040860013321206253549872925975802755687319668597748612897945731362603333171382453670310642356027523341277677770484403662930980516568 : Int) * 3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 + (38394573393210524907421980751542723949696461866981987623364653933358122000266698650040211877182022415325505873670270351121840731184219756179 : Int) * 53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625) * (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 : Int) = (669934716476723831914293277404890668232411713116992187870520797493265794820669575538606102575392258961074539644253733123305269512690014444361580349505692893 : Int) * 53229123266830055945097209046443988017314086771424630315120547792896764054660896999278356721093732309938926341972469021606207666015625 * 3215544164887406783004090955623030244644934334849368390330963976392628468163237076453570612111916230128272273332099856125678877403343535985603379200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) = N3.frac (669934716476723831914293277404890668232411713116992187870520797493265794820669575538606102575392258961074539644253733123305269512690014444361580349505692893) (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1208726434694 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((669934716476723831914293277404890668232411713116992187870520797493265794820669575538606102575392258961074539644253733123305269512690014444361580349505692893 : Int) * 1208726434694 + (1 : Int) * 7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000) * (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 : Int) = (669934716482576435911113444364866166072932731321924792912271197865293517753612848056212423445329540950648155608970948467846060977142411994854293309505692893 : Int) * 7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 * 1208726434694 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogUp - q11EdgeS003G034082P00LogDown) / q11EdgeS003G034082P00LogDown)) = N3.frac (669934716482576435911113444364866166072932731321924792912271197865293517753612848056212423445329540950648155608970948467846060977142411994854293309505692893) (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G034082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (345419783337514400518017583123567702061467555501396995055084020901551886228472732822160905597959751283310498111846664232250660658562293904703488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((669934716482576435911113444364866166072932731321924792912271197865293517753612848056212423445329540950648155608970948467846060977142411994854293309505692893 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000) * (345419783337514400518017583123567702061467555501396995055084020901551886228472732822160905597959751283310498111846664232250660658562293904703488000000000000000000000 : Int) = (511565153938301367311677233465845589343434067753911359035526016639958656247870648772810688524847377507652295118025203292350737273185824778426234300224987648198715593 : Int) * 7074197162752294922609000102370666538218855536668610458728120748063782629959121568197855346646215706282199001330619683476493530287355779168327434240000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogUp - q11EdgeS003G034082P00LogDown) / q11EdgeS003G034082P00LogDown)) + ((q11EdgeS003G034082P00LogK : Rat) * L2.hi)) = N3.frac (511565153938301367311677233465845589343434067753911359035526016639958656247870648772810688524847377507652295118025203292350737273185824778426234300224987648198715593) (345419783337514400518017583123567702061467555501396995055084020901551886228472732822160905597959751283310498111846664232250660658562293904703488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (115139927779171466839339194374522567353822518500465665018361340300517295409490910940720301865986583761103499370615554744083553552854097968234496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1628371802231 : Int) * 115139927779171466839339194374522567353822518500465665018361340300517295409490910940720301865986583761103499370615554744083553552854097968234496000000000000000000000 ≤ (170521717979338529127540010578918098785987555052123133402749877842126347547225163835899938373788162533428017867158982572233269299129923658994537129516049939602425789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105888855628488869437569113043287017523704373758128569251455269168507130443995832414983280594552310995159578111039343360678400483855822021902028209969665541631115264 rfl
  have hInt114 : (170521717979338529127540010578918098785987555052123133402749877842126347547225163835899938373788162533428017867158982572233269299129923658994537129516049939602425789 : Int) * 1099511627776 < ((1628371802231 : Int)+1) * 115139927779171466839339194374522567353822518500465665018361340300517295409490910940720301865986583761103499370615554744083553552854097968234496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9251072150682597401770081331235549830118144742337095766906071132010164965495078525737021271434272765943921259576211383405153068998275946332467790030334458368884735 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogK : Rat) * L2.lo))) = N3.frac (1628371802231) 1099511627776 := root129_rdn_cert (1628371802231 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (345419783337514400518017583123567702061467555501396995055084020901551886228472732822160905597959751283310498111846664232250660658562293904703488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1628371802233 : Int)-1) * 345419783337514400518017583123567702061467555501396995055084020901551886228472732822160905597959751283310498111846664232250660658562293904703488000000000000000000000 < (511565153938301367311677233465845589343434067753911359035526016639958656247870648772810688524847377507652295118025203292350737273185824778426234300224987648198715593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286465138531345881963459079770485939230839332411216738553001832920724307593883553403326446000754267808843565058492634598519271814456186845755236100463815971903111167 rfl
  have hInt118 : (511565153938301367311677233465845589343434067753911359035526016639958656247870648772810688524847377507652295118025203292350737273185824778426234300224987648198715593 : Int) * 1099511627776 ≤ (1628371802233 : Int) * 345419783337514400518017583123567702061467555501396995055084020901551886228472732822160905597959751283310498111846664232250660658562293904703488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58954644806168518554558503353081762830628223090180256502082187980827578634589179418834459597205483474466933053354029633731388844106107058948251899536184028096888832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogUp - q11EdgeS003G034082P00LogDown) / q11EdgeS003G034082P00LogDown)) + ((q11EdgeS003G034082P00LogK : Rat) * L2.hi))) = N3.frac (1628371802233) 1099511627776 := root129_rup_cert (1628371802233 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G034082P00LogPositive.lo = N3.frac (1628371802231) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G034082P00LogPositive.hi = N3.frac (1628371802233) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1628371802231 : Int) * 1099511627776 = (1628371802231 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogK : Rat) * L2.lo))) = q11EdgeS003G034082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1628371802233 : Int) * 1099511627776 = (1628371802233 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G034082P00LogY * q11EdgeS003G034082P00LogP6) / ((1 : Rat) - (q11EdgeS003G034082P00LogY ^ 2))))) + ((q11EdgeS003G034082P00LogUp - q11EdgeS003G034082P00LogDown) / q11EdgeS003G034082P00LogDown)) + ((q11EdgeS003G034082P00LogK : Rat) * L2.hi))) = q11EdgeS003G034082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G034082P00LogValue : QI := ⟨((1628371802231 : Rat) / 1099511627776), ((1628371802233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082P00LogValue_exact : logI q11EdgeS003G034082P00LogArgument = q11EdgeS003G034082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082P00LogArgument q11EdgeS003G034082P00LogK q11EdgeS003G034082P00LogPositive q11EdgeS003G034082P00LogValue q11EdgeS003G034082P00LogK_exact q11EdgeS003G034082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P00LogArgument = N3.frac (7520140964375346300711478023217513630848241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (7520140964375346300711478023217513630848241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7520140964375346300711478023217513630848240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P00LogPositive.lo = N3.frac (1628371802231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082P00LogPositive.hi = N3.frac (1628371802233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082P00LogValue.lo = N3.frac (1628371802231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082P00LogValue.hi = N3.frac (1628371802233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1628371802231 : Int) * 1099511627776 = (1628371802231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082P00LogPositive.lo = q11EdgeS003G034082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1628371802233 : Int) * 1099511627776 = (1628371802233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082P00LogPositive.hi = q11EdgeS003G034082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082P00AtanMagnitude : Rat := ((2672395476116984999079 : Rat) / 615177522025000000000)
def q11EdgeS003G034082P00AtanReduced : Rat := ((615177522025000000000 : Rat) / 2672395476116984999079)
def q11EdgeS003G034082P00AtanRatio : Rat := ((-211685388016984999079 : Rat) / 11304759426492939996316)
def q11EdgeS003G034082P00AtanDown : Rat := ((-10294360843 : Rat) / 549755813888)
def q11EdgeS003G034082P00AtanUp : Rat := ((-20588721685 : Rat) / 1099511627776)
def q11EdgeS003G034082P00AtanIndex : Nat := 1
theorem q11EdgeS003G034082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082P00AtanArgument = q11EdgeS003G034082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082P00AtanArgument = N3.frac (2672395476116984999079) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (2672395476116984999079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2672395476116984999079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082P00AtanMagnitude = N3.frac (2672395476116984999079) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2672395476116984999079 : Int) * 615177522025000000000 = (2672395476116984999079 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082P00AtanArgument = q11EdgeS003G034082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082P00AtanMagnitude = q11EdgeS003G034082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G034082P00AtanMagnitude = N3.frac (2672395476116984999079) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (2672395476116984999079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057217954091984999078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (2672395476116984999079 : Int) = (615177522025000000000 : Int) * 1 * (2672395476116984999079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082P00AtanMagnitude) = N3.frac (615177522025000000000) (2672395476116984999079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082P00AtanReduced = N3.frac (615177522025000000000) (2672395476116984999079) := rfl
  have hInt14 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 2672395476116984999079 = (615177522025000000000 : Int) * 2672395476116984999079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082P00AtanMagnitude) = q11EdgeS003G034082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082P00AtanIndex_exact : atIdx q11EdgeS003G034082P00AtanReduced = q11EdgeS003G034082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G034082P00AtanReduced = N3.frac (615177522025000000000) (2672395476116984999079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2672395476116984999079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2672395476116984999078 rfl
  have hInt12 : (1 : Int) * 2672395476116984999079 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2249024700083015000921 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2672395476116984999079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2672395476116984999078 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (615177522025000000000 : Int) * 8 < (3 : Int) * 2672395476116984999079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3095766252150954997236 rfl
  have hBridge25 : q11EdgeS003G034082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082P00AtanIndex]
theorem q11EdgeS003G034082P00AtanRatio_exact : (q11EdgeS003G034082P00AtanReduced - (q11EdgeS003G034082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082P00AtanReduced * ((q11EdgeS003G034082P00AtanIndex : Rat) / 4)) = q11EdgeS003G034082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G034082P00AtanReduced = N3.frac (615177522025000000000) (2672395476116984999079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10689581904467939996316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 4 - (1 : Int) * 2672395476116984999079) * (10689581904467939996316 : Int) = (-211685388016984999079 : Int) * 2672395476116984999079 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082P00AtanReduced - ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-211685388016984999079) (10689581904467939996316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (2672395476116984999079 : Int) = (153794380506250000000 : Int) * 2672395476116984999079 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082P00AtanReduced * ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (153794380506250000000) (2672395476116984999079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2672395476116984999079 + (153794380506250000000 : Int) * 1) * (2672395476116984999079 : Int) = (2826189856623234999079 : Int) * 1 * 2672395476116984999079 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082P00AtanReduced * ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2826189856623234999079) (2672395476116984999079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10689581904467939996316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2672395476116984999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11304759426492939996316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2826189856623234999079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-211685388016984999079 : Int) * 2672395476116984999079 * (11304759426492939996316 : Int) = (-211685388016984999079 : Int) * 10689581904467939996316 * (2826189856623234999079 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082P00AtanReduced - ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P00AtanReduced * ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-211685388016984999079) (11304759426492939996316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082P00AtanRatio = N3.frac (-211685388016984999079) (11304759426492939996316) := rfl
  have hInt35 : (11304759426492939996316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11304759426492939996316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-211685388016984999079 : Int) * 11304759426492939996316 = (-211685388016984999079 : Int) * 11304759426492939996316 := rfl
  have hBridge38 : ((q11EdgeS003G034082P00AtanReduced - ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082P00AtanReduced * ((q11EdgeS003G034082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082P00AtanDown_exact : rdn q11EdgeS003G034082P00AtanRatio = q11EdgeS003G034082P00AtanDown := by
  have hBridge1 : q11EdgeS003G034082P00AtanRatio = N3.frac (-211685388016984999079) (11304759426492939996316) := rfl
  have hInt2 : 0 < (11304759426492939996316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20588721686 : Int) * 11304759426492939996316 ≤ (-211685388016984999079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4298775554922838490472 rfl
  have hInt4 : (-211685388016984999079 : Int) * 1099511627776 < ((-20588721686 : Int)+1) * 11304759426492939996316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7005983871570101505843 rfl
  have hBridge5 : (rdn q11EdgeS003G034082P00AtanRatio) = N3.frac (-20588721686) 1099511627776 := root129_rdn_cert (-20588721686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20588721686 : Int) * 549755813888 = (-10294360843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082P00AtanRatio) = q11EdgeS003G034082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082P00AtanUp_exact : rup q11EdgeS003G034082P00AtanRatio = q11EdgeS003G034082P00AtanUp := by
  have hBridge1 : q11EdgeS003G034082P00AtanRatio = N3.frac (-211685388016984999079) (11304759426492939996316) := rfl
  have hInt2 : 0 < (11304759426492939996316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20588721685 : Int)-1) * 11304759426492939996316 < (-211685388016984999079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4298775554922838490471 rfl
  have hInt4 : (-211685388016984999079 : Int) * 1099511627776 ≤ (-20588721685 : Int) * 11304759426492939996316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7005983871570101505844 rfl
  have hBridge5 : (rup q11EdgeS003G034082P00AtanRatio) = N3.frac (-20588721685) 1099511627776 := root129_rup_cert (-20588721685 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082P00AtanUp = N3.frac (-20588721685) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20588721685 : Int) * 1099511627776 = (-20588721685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082P00AtanRatio) = q11EdgeS003G034082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082P00AtanH0 : Rat := ((8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G034082P00AtanH1 : Rat := ((9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G034082P00AtanH2 : Rat := ((19126850549454903280458508233954518656665414637204309742845374707696509837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G034082P00AtanH3 : Rat := ((9040575883574232431475576737848135184363220832015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G034082P00AtanH4 : Rat := ((3323592239153737205406143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G034082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082P00AtanP1 : Rat := ((105973865165891670649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G034082P00AtanP2 : Rat := ((11230460098198588047483223160716288081201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G034082P00AtanP3 : Rat := ((1190135264197423700781697047568536046348819069161400460369449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G034082P00AtanP4 : Rat := ((126123234017230639890439571274310627685938763000718807589543636245590610369602401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G034082P00AtanP5 : Rat := ((13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G034082P00AtanP6 : Rat := ((1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G034082P00AtanH6_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 6 0 = q11EdgeS003G034082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082P00AtanH5_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 5 1 = q11EdgeS003G034082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-105973865165891670649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH6)) = q11EdgeS003G034082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P00AtanDown ^ 2) 5 0 q11EdgeS003G034082P00AtanH6 q11EdgeS003G034082P00AtanH5 q11EdgeS003G034082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_032892191347ec6d : q11EdgeS003G034082P00AtanH4 = N3.frac (3323592239153737205406143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanH4_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 4 2 = q11EdgeS003G034082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH4 = N3.frac (3323592239153737205406143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_032892191347ec6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-105973865165891670649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-105973865165891670649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH5) = N3.frac (-105973865165891670649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-105973865165891670649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323592239153737205406143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH5)) = N3.frac (3323592239153737205406143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323592239153737205406143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323592239153737205406143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH5)) = q11EdgeS003G034082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P00AtanDown ^ 2) 4 1 q11EdgeS003G034082P00AtanH5 q11EdgeS003G034082P00AtanH4 q11EdgeS003G034082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_686cad7ba08a27bb : q11EdgeS003G034082P00AtanH3 = N3.frac (9040575883574232431475576737848135184363220832015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanH3_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 3 3 = q11EdgeS003G034082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH3 = N3.frac (9040575883574232431475576737848135184363220832015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_686cad7ba08a27bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P00AtanH4 = N3.frac (3323592239153737205406143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_032892191347ec6d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-105973865165891670649 : Int) * (3323592239153737205406143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-352213915818482129960452083409428536837396807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH4) = N3.frac (-352213915818482129960452083409428536837396807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-352213915818482129960452083409428536837396807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040575883574232431475576737848135184363220832015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH4)) = N3.frac (9040575883574232431475576737848135184363220832015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040575883574232431475576737848135184363220832015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040575883574232431475576737848135184363220832015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH4)) = q11EdgeS003G034082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P00AtanDown ^ 2) 3 2 q11EdgeS003G034082P00AtanH4 q11EdgeS003G034082P00AtanH3 q11EdgeS003G034082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0d01623df5c28b50 : q11EdgeS003G034082P00AtanH2 = N3.frac (19126850549454903280458508233954518656665414637204309742845374707696509837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanH2_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 2 4 = q11EdgeS003G034082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH2 = N3.frac (19126850549454903280458508233954518656665414637204309742845374707696509837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d01623df5c28b50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P00AtanH3 = N3.frac (9040575883574232431475576737848135184363220832015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_686cad7ba08a27bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-105973865165891670649 : Int) * (9040575883574232431475576737848135184363220832015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-958064769707907662127003255479179505811886730400357613028488135027735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH3) = N3.frac (-958064769707907662127003255479179505811886730400357613028488135027735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-958064769707907662127003255479179505811886730400357613028488135027735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126850549454903280458508233954518656665414637204309742845374707696509837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH3)) = N3.frac (19126850549454903280458508233954518656665414637204309742845374707696509837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126850549454903280458508233954518656665414637204309742845374707696509837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126850549454903280458508233954518656665414637204309742845374707696509837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH3)) = q11EdgeS003G034082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P00AtanDown ^ 2) 2 3 q11EdgeS003G034082P00AtanH3 q11EdgeS003G034082P00AtanH2 q11EdgeS003G034082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64908432077875f6 : q11EdgeS003G034082P00AtanH1 = N3.frac (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanH1_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 1 5 = q11EdgeS003G034082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH1 = N3.frac (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64908432077875f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P00AtanH2 = N3.frac (19126850549454903280458508233954518656665414637204309742845374707696509837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d01623df5c28b50
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-105973865165891670649 : Int) * (19126850549454903280458508233954518656665414637204309742845374707696509837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2026946281176094935734184591166457101918479648768978371690601629131331179579594060326392674213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH2) = N3.frac (-2026946281176094935734184591166457101918479648768978371690601629131331179579594060326392674213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2026946281176094935734184591166457101918479648768978371690601629131331179579594060326392674213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH2)) = N3.frac (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH2)) = q11EdgeS003G034082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P00AtanDown ^ 2) 1 4 q11EdgeS003G034082P00AtanH2 q11EdgeS003G034082P00AtanH1 q11EdgeS003G034082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5dba05e5f6f5eab7 : q11EdgeS003G034082P00AtanH0 = N3.frac (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanH0_exact : hsum (-q11EdgeS003G034082P00AtanDown ^ 2) 0 6 = q11EdgeS003G034082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge8 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (-105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082P00AtanH0 = N3.frac (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5dba05e5f6f5eab7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082P00AtanH1 = N3.frac (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64908432077875f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-105973865165891670649 : Int) * (9634945813440117440869930153790992497453252314577535511037813527412524072244794762488584585496667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1021052448514175448867064820861951062261453050766322184523220723220375491215915503663290101747861200287346264051226883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH1) = N3.frac (-1021052448514175448867064820861951062261453050766322184523220723220375491215915503663290101747861200287346264051226883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1021052448514175448867064820861951062261453050766322184523220723220375491215915503663290101747861200287346264051226883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH1)) = N3.frac (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082P00AtanDown ^ 2)) * q11EdgeS003G034082P00AtanH1)) = q11EdgeS003G034082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082P00AtanDown ^ 2) 0 5 q11EdgeS003G034082P00AtanH1 q11EdgeS003G034082P00AtanH0 q11EdgeS003G034082P00AtanH1_exact hBridge33
theorem q11EdgeS003G034082P00AtanP0_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84acf46d4e973ad3 : q11EdgeS003G034082P00AtanP1 = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanP1_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP1 = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84acf46d4e973ad3
  have hBridge2 : q11EdgeS003G034082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge10 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (105973865165891670649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00AtanP0 * (q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105973865165891670649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (105973865165891670649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P00AtanP0 * (q11EdgeS003G034082P00AtanDown ^ 2)) = q11EdgeS003G034082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00AtanDown ^ 2) 0 q11EdgeS003G034082P00AtanP0 q11EdgeS003G034082P00AtanP1 q11EdgeS003G034082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d16e62eae49051e7 : q11EdgeS003G034082P00AtanP2 = N3.frac (11230460098198588047483223160716288081201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanP2_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP2 = N3.frac (11230460098198588047483223160716288081201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d16e62eae49051e7
  have hBridge2 : q11EdgeS003G034082P00AtanP1 = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84acf46d4e973ad3
  have hBridge3 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge10 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105973865165891670649 : Int) * (105973865165891670649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11230460098198588047483223160716288081201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00AtanP1 * (q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (11230460098198588047483223160716288081201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11230460098198588047483223160716288081201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11230460098198588047483223160716288081201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P00AtanP1 * (q11EdgeS003G034082P00AtanDown ^ 2)) = q11EdgeS003G034082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00AtanDown ^ 2) 1 q11EdgeS003G034082P00AtanP1 q11EdgeS003G034082P00AtanP2 q11EdgeS003G034082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b80061efab451905 : q11EdgeS003G034082P00AtanP3 = N3.frac (1190135264197423700781697047568536046348819069161400460369449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanP3_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP3 = N3.frac (1190135264197423700781697047568536046348819069161400460369449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b80061efab451905
  have hBridge2 : q11EdgeS003G034082P00AtanP2 = N3.frac (11230460098198588047483223160716288081201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d16e62eae49051e7
  have hBridge3 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge10 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11230460098198588047483223160716288081201 : Int) * (105973865165891670649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1190135264197423700781697047568536046348819069161400460369449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00AtanP2 * (q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (1190135264197423700781697047568536046348819069161400460369449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1190135264197423700781697047568536046348819069161400460369449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1190135264197423700781697047568536046348819069161400460369449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P00AtanP2 * (q11EdgeS003G034082P00AtanDown ^ 2)) = q11EdgeS003G034082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00AtanDown ^ 2) 2 q11EdgeS003G034082P00AtanP2 q11EdgeS003G034082P00AtanP3 q11EdgeS003G034082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08d721d5faaf126c : q11EdgeS003G034082P00AtanP4 = N3.frac (126123234017230639890439571274310627685938763000718807589543636245590610369602401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanP4_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP4 = N3.frac (126123234017230639890439571274310627685938763000718807589543636245590610369602401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_08d721d5faaf126c
  have hBridge2 : q11EdgeS003G034082P00AtanP3 = N3.frac (1190135264197423700781697047568536046348819069161400460369449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b80061efab451905
  have hBridge3 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge10 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1190135264197423700781697047568536046348819069161400460369449 : Int) * (105973865165891670649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (126123234017230639890439571274310627685938763000718807589543636245590610369602401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00AtanP3 * (q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (126123234017230639890439571274310627685938763000718807589543636245590610369602401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126123234017230639890439571274310627685938763000718807589543636245590610369602401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (126123234017230639890439571274310627685938763000718807589543636245590610369602401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P00AtanP3 * (q11EdgeS003G034082P00AtanDown ^ 2)) = q11EdgeS003G034082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00AtanDown ^ 2) 3 q11EdgeS003G034082P00AtanP3 q11EdgeS003G034082P00AtanP4 q11EdgeS003G034082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d134a97c76c7cbb3 : q11EdgeS003G034082P00AtanP5 = N3.frac (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanP5_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP5 = N3.frac (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d134a97c76c7cbb3
  have hBridge2 : q11EdgeS003G034082P00AtanP4 = N3.frac (126123234017230639890439571274310627685938763000718807589543636245590610369602401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_08d721d5faaf126c
  have hBridge3 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge10 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126123234017230639890439571274310627685938763000718807589543636245590610369602401 : Int) * (105973865165891670649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00AtanP4 * (q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P00AtanP4 * (q11EdgeS003G034082P00AtanDown ^ 2)) = q11EdgeS003G034082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00AtanDown ^ 2) 4 q11EdgeS003G034082P00AtanP4 q11EdgeS003G034082P00AtanP5 q11EdgeS003G034082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_494413155af508d5 : q11EdgeS003G034082P00AtanP6 = N3.frac (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanP6_exact : (q11EdgeS003G034082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G034082P00AtanP6 = N3.frac (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_494413155af508d5
  have hBridge2 : q11EdgeS003G034082P00AtanP5 = N3.frac (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d134a97c76c7cbb3
  have hBridge3 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10294360843 : Int) * (-10294360843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105973865165891670649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082P00AtanDown ^ 2) = (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanDown) := pow_two q11EdgeS003G034082P00AtanDown
  have hBridge10 : (q11EdgeS003G034082P00AtanDown ^ 2) = N3.frac (105973865165891670649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13365766596028201504386236420657995228129636751101384098552984098003900668843221361170830667771628249 : Int) * (105973865165891670649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082P00AtanP5 * (q11EdgeS003G034082P00AtanDown ^ 2)) = N3.frac (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082P00AtanP5 * (q11EdgeS003G034082P00AtanDown ^ 2)) = q11EdgeS003G034082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082P00AtanDown ^ 2) 5 q11EdgeS003G034082P00AtanP5 q11EdgeS003G034082P00AtanP6 q11EdgeS003G034082P00AtanP5_exact hBridge19
def q11EdgeS003G034082P00AtanSeries : QI := ⟨((-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599 : Rat) / (3465 * 2 ^ 507)), ((-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G034082P00AtanShifted : QI := ⟨((31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369 : Rat) / (330448150634765625 * 2 ^ 507)), ((31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS003G034082P00AtanPositive : QI := ⟨((186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937 : Rat) / (330448150634765625 * 2 ^ 507)), ((186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS003G034082P00AtanValue : QI := ⟨((369584563327 : Rat) / 274877906944), ((739169126655 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cfcc24ea98230be8 : q11EdgeS003G034082P00AtanSeries.lo = N3.frac (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27957a279f5f3a24 : q11EdgeS003G034082P00AtanSeries.hi = N3.frac (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanSeries_exact : atser q11EdgeS003G034082P00AtanRatio = q11EdgeS003G034082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082P00AtanRatio q11EdgeS003G034082P00AtanDown q11EdgeS003G034082P00AtanUp q11EdgeS003G034082P00AtanH0 q11EdgeS003G034082P00AtanP6 q11EdgeS003G034082P00AtanSeries
    q11EdgeS003G034082P00AtanDown_exact q11EdgeS003G034082P00AtanUp_exact q11EdgeS003G034082P00AtanH0_exact q11EdgeS003G034082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P00AtanDown = N3.frac (-10294360843) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G034082P00AtanUp = N3.frac (-20588721685) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G034082P00AtanH0 = N3.frac (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5dba05e5f6f5eab7
  have hBridge7 : q11EdgeS003G034082P00AtanP6 = N3.frac (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_494413155af508d5
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10294360843 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10294360842 rfl
  have hBridge11 : q11EdgeS003G034082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-10294360843 : Int) * (8736767841663925534666132867786985846352221527567651130899690324602310884556005509683564394581531031304990476866388289277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-89939440763606738989734877272381643161683523679454072835418439438411988717286036559378742624249114419655501155541244947966905580511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanH0) = N3.frac (-89939440763606738989734877272381643161683523679454072835418439438411988717286036559378742624249114419655501155541244947966905580511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G034082P00AtanDown) = N3.frac (10294360843) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10294360843) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10294360843 : Int) * (1416421947086271512538340161782341458660899091813751999962917831034209534415598674766884344987843301053432077229572563601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14581158629250731401541072497666421000894262825941750437331198771825056824545199885922906354152557389384311826592263720361261475643 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) = N3.frac (14581158629250731401541072497666421000894262825941750437331198771825056824545199885922906354152557389384311826592263720361261475643) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14581158629250731401541072497666421000894262825941750437331198771825056824545199885922906354152557389384311826592263720361261475643 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1121627586865440877041620961358955461607250986610903879794707597832696678811169221994069719550196722260331678968635670797020113511 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) / (13 : Rat)) = N3.frac (1121627586865440877041620961358955461607250986610903879794707597832696678811169221994069719550196722260331678968635670797020113511) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-89939440763606738989734877272381643161683523679454072835418439438411988717286036559378742624249114419655501155541244947966905580511 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (1121627586865440877041620961358955461607250986610903879794707597832696678811169221994069719550196722260331678968635670797020113511 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanH0) - (((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) / (13 : Rat))) = N3.frac (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-89939440763606738989734877272381643161683523679454072835418439438411988717286036559378742624249114419655501155541244947966905580511 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (1121627586865440877041620961358955461607250986610903879794707597832696678811169221994069719550196722260331678968635670797020113511 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-27182528035206166644284884276949900909744631364598786300650833545685229776678615735841947024721297447511641785852818218657744901515123042943174311090918369 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanH0) + (((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) / (13 : Rat))) = N3.frac (-27182528035206166644284884276949900909744631364598786300650833545685229776678615735841947024721297447511641785852818218657744901515123042943174311090918369) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20588721685 : Int) * 549755813888 - (-10294360843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G034082P00AtanUp - q11EdgeS003G034082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-27182528035206166644284884276949900909744631364598786300650833545685229776678615735841947024721297447511641785852818218657744901515123042943174311090918369 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanH0) + (((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P00AtanUp - q11EdgeS003G034082P00AtanDown)) = N3.frac (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G034082P00AtanSeries.lo = N3.frac (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfcc24ea98230be8
  have hBridge53 : q11EdgeS003G034082P00AtanSeries.hi = N3.frac (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27957a279f5f3a24
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanH0) - (((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) / (13 : Rat))) = q11EdgeS003G034082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G034082P00AtanDown * q11EdgeS003G034082P00AtanH0) + (((-q11EdgeS003G034082P00AtanDown) * q11EdgeS003G034082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G034082P00AtanUp - q11EdgeS003G034082P00AtanDown)) = q11EdgeS003G034082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e63763e58c77c76 : q11EdgeS003G034082P00AtanShifted.lo = N3.frac (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_602d459fe857211a : q11EdgeS003G034082P00AtanShifted.hi = N3.frac (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanShifted_exact : atanS q11EdgeS003G034082P00AtanReduced = q11EdgeS003G034082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082P00AtanReduced q11EdgeS003G034082P00AtanRatio q11EdgeS003G034082P00AtanIndex q11EdgeS003G034082P00AtanSeries q11EdgeS003G034082P00AtanShifted
    q11EdgeS003G034082P00AtanIndex_exact q11EdgeS003G034082P00AtanRatio_exact q11EdgeS003G034082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082P00AtanSeries.lo = N3.frac (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfcc24ea98230be8
  have hBridge9 : q11EdgeS003G034082P00AtanSeries.hi = N3.frac (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27957a279f5f3a24
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-27182528035206166644292657156126878415022529797861003861999771795022443340565593059494927612705458850220060689009301081943009000050375688141797660477549599 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082P00AtanSeries.lo) = N3.frac (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-27182528033885749319230573598026898663500329454269331641918640547915823176934729862427580829199219731799361551469419742542550327744038175300506597640442849 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082P00AtanSeries.hi) = N3.frac (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082P00AtanShifted.lo = N3.frac (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e63763e58c77c76
  have hBridge21 : q11EdgeS003G034082P00AtanShifted.hi = N3.frac (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_602d459fe857211a
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082P00AtanSeries.lo) = q11EdgeS003G034082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082P00AtanSeries.hi) = q11EdgeS003G034082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5014a0305754f6a1 : q11EdgeS003G034082P00AtanPositive.lo = N3.frac (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf09c80fadb7af75 : q11EdgeS003G034082P00AtanPositive.hi = N3.frac (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G034082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082P00AtanPositive_exact : atanP q11EdgeS003G034082P00AtanMagnitude = q11EdgeS003G034082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082P00AtanMagnitude q11EdgeS003G034082P00AtanReduced q11EdgeS003G034082P00AtanShifted q11EdgeS003G034082P00AtanPositive
    q11EdgeS003G034082P00AtanReduced_exact q11EdgeS003G034082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P00AtanMagnitude = N3.frac (2672395476116984999079) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (2672395476116984999079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057217954091984999078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082P00AtanShifted.lo = N3.frac (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e63763e58c77c76
  have hBridge24 : q11EdgeS003G034082P00AtanShifted.hi = N3.frac (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_602d459fe857211a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (31326386869632172416652079067695009756780760173057424182034159877948873313490555624914719798377976367740716409257493763146925845224387118157295494432264349739562593623023 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P00AtanShifted.hi) = N3.frac (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (31326386869506247607390212310976548392425796857831286470312417113702060459248791368225329491307335647794393487481995242967217250273248774515126768647622232329472668132369 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P00AtanShifted.lo) = N3.frac (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082P00AtanPositive.lo = N3.frac (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5014a0305754f6a1
  have hBridge46 : q11EdgeS003G034082P00AtanPositive.hi = N3.frac (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf09c80fadb7af75
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082P00AtanShifted.hi) = q11EdgeS003G034082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082P00AtanShifted.lo) = q11EdgeS003G034082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082P00AtanValue_exact : atanI q11EdgeS003G034082P00AtanArgument = q11EdgeS003G034082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082P00AtanArgument q11EdgeS003G034082P00AtanMagnitude q11EdgeS003G034082P00AtanPositive q11EdgeS003G034082P00AtanValue
    q11EdgeS003G034082P00AtanMagnitude_exact q11EdgeS003G034082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P00AtanArgument = N3.frac (2672395476116984999079) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (2672395476116984999079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2672395476116984999079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082P00AtanPositive.lo = N3.frac (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5014a0305754f6a1
  have hBridge10 : q11EdgeS003G034082P00AtanPositive.hi = N3.frac (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf09c80fadb7af75
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1478338253308 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21001720240040868853536495138167008868570595374210839113095375274672764159573383577514762848978986176321242134598035242833485417645969445672782483215057843233146758234112 rfl
  have hInt13 : (186159462161885414440816451467399251595095674753436778021689757702736008317600768486869816218936170186934358955055279434064511349221715039736933133672217923242379636433937 : Int) * 1099511627776 < ((1478338253308 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117454071463574018592700105197619503123991229449265961369809954198631723200560861206061053434093009728559401914498591295825423199681824584231799402736942156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS003G034082P00AtanPositive.lo) = N3.frac (1478338253308) 1099511627776 := root129_rdn_cert (1478338253308 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1478338253310 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21001721306492184686519138871665196467209731438282246998642765582429229268538400325307709832706470295101373098054604991325949741643657607488419398376549402919519310053375 rfl
  have hInt17 : (186159462162011339250770597182635787396681821070341848293374309591100205174257059390925728962807482130798560958246137933768623164418336516072396402543499010801992471354351 : Int) * 1099511627776 ≤ (1478338253310 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117454070397122702759717461464121315525352093385194553484262563890875258091595844458268106450365525609779270951042021547332958875684136422416162487575450597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS003G034082P00AtanPositive.hi) = N3.frac (1478338253310) 1099511627776 := root129_rup_cert (1478338253310 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082P00AtanValue.lo = N3.frac (369584563327) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G034082P00AtanValue.hi = N3.frac (739169126655) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478338253308 : Int) * 274877906944 = (369584563327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082P00AtanPositive.lo) = q11EdgeS003G034082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478338253310 : Int) * 549755813888 = (739169126655 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082P00AtanPositive.hi) = q11EdgeS003G034082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082P00 : EV := ⟨⟨((112360355491 : Rat) / 1099511627776), ((112360355495 : Rat) / 1099511627776)⟩, ⟨((1628371802231 : Rat) / 2199023255552), ((1628371802233 : Rat) / 2199023255552)⟩, ⟨((369584563327 : Rat) / 274877906944), ((739169126655 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G034082P00AtU_exact : edge q11EdgeS003G034082P00U q11EdgeS003G034082Y = q11EdgeS003G034082P00 := by
  refine q11Edge082_exact q11EdgeS003G034082P00U q11EdgeS003G034082Y q11EdgeS003G034082P00LogArgument q11EdgeS003G034082P00AtanArgument q11EdgeS003G034082P00LogValue q11EdgeS003G034082P00AtanValue q11EdgeS003G034082P00
    q11EdgeS003G034082P00LogArgument_exact q11EdgeS003G034082P00AtanArgument_exact q11EdgeS003G034082P00LogValue_exact q11EdgeS003G034082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082P00U = N3.frac (2672395476116984999079) (1307732443485794605000) := rfl
  have hBridge5 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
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
  have hInt17 : 0 < (1307732443485794605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307732443485794604999 rfl
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (2672395476116984999079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2672395476116984999079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082P00LogValue.lo = N3.frac (1628371802231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082P00LogValue.hi = N3.frac (1628371802233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1628371802231 : Int) * (2199023255552 : Int) = (1628371802231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) = N3.frac (1628371802231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1628371802233 : Int) * (2199023255552 : Int) = (1628371802233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) = N3.frac (1628371802233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082P00AtanValue.lo = N3.frac (369584563327) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G034082P00AtanValue.hi = N3.frac (739169126655) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1628371802231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-570651453321 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) - (1 : Rat)) = N3.frac (-570651453321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2672395476116984999079 : Int) * (-570651453321 : Int) * (2875734055265103907352697896960000 : Int) = (-1525006362294623235537187196491359 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1525006362294623235537187196491359) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (66078447961054777282920448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (369584563327 : Int) * (66078447961054777282920448 : Int) = (41794138942315358414921875 : Int) * 261546488697158921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.lo) = N3.frac (41794138942315358414921875) (66078447961054777282920448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (66078447961054777282920448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1525006362294623235537187196491359 : Int) * 66078447961054777282920448 + (41794138942315358414921875 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (293874564474941162680212803508641 : Int) * 2875734055265103907352697896960000 * 66078447961054777282920448 := rfl
  have hBridge57 : ((q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.lo)) = N3.frac (293874564474941162680212803508641) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1628371802233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-570651453319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) - (1 : Rat)) = N3.frac (-570651453319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2672395476116984999079 : Int) * (-570651453319 : Int) * (2875734055265103907352697896960000 : Int) = (-1525006362289278444584953226493201 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1525006362289278444584953226493201) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (739169126655 : Int) * (2246667230675862427619295232 : Int) = (1421000724040644615863671875 : Int) * 261546488697158921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.hi) = N3.frac (1421000724040644615863671875) (2246667230675862427619295232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2246667230675862427619295232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1525006362289278444584953226493201 : Int) * 2246667230675862427619295232 + (1421000724040644615863671875 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (293874564482746663720546773506799 : Int) * 2875734055265103907352697896960000 * 2246667230675862427619295232 := rfl
  have hBridge77 : ((q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.hi)) = N3.frac (293874564482746663720546773506799) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (112360355491 : Int) * 2875734055265103907352697896960000 ≤ (293874564474941162680212803508641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643505263144538111508621784252416 rfl
  have hInt80 : (293874564474941162680212803508641 : Int) * 1099511627776 < ((112360355491 : Int)+1) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232228792120565795844076112707583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.lo))) = N3.frac (112360355491) 1099511627776 := root129_rdn_cert (112360355491 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((112360355495 : Int)-1) * 2875734055265103907352697896960000 < (293874564482746663720546773506799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598542251814091172793578395009023 rfl
  have hInt84 : (293874564482746663720546773506799 : Int) * 1099511627776 ≤ (112360355495 : Int) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2277191803451012734559119501950976 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.hi))) = N3.frac (112360355495) 1099511627776 := root129_rup_cert (112360355495 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082P00.g.lo = N3.frac (112360355491) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (112360355491 : Int) * 1099511627776 = (112360355491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.lo))) = q11EdgeS003G034082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082P00.g.hi = N3.frac (112360355495) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (112360355495 : Int) * 1099511627776 = (112360355495 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082P00AtanValue.hi))) = q11EdgeS003G034082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082P00.l.lo = N3.frac (1628371802231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1628371802231 : Int) * 2199023255552 = (1628371802231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.lo) = q11EdgeS003G034082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082P00.l.hi = N3.frac (1628371802233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1628371802233 : Int) * 2199023255552 = (1628371802233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082P00LogValue.hi) = q11EdgeS003G034082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082P00.a.lo = N3.frac (369584563327) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (369584563327 : Int) * 274877906944 = (369584563327 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G034082P00AtanValue.lo = q11EdgeS003G034082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082P00.a.hi = N3.frac (739169126655) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (739169126655 : Int) * 549755813888 = (739169126655 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G034082P00AtanValue.hi = q11EdgeS003G034082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082P00_exact : edge (q11EdgeS003G034082X - pinnedEdge 0) q11EdgeS003G034082Y = q11EdgeS003G034082P00 := by
  rw [q11EdgeS003G034082P00U_exact]
  exact q11EdgeS003G034082P00AtU_exact

end Li2Lean.P0.Q11Data
end
