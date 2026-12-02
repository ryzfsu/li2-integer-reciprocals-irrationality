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
def q11EdgeS003G034082E0U : Rat := ((2999328586988433650329 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082E0LogArgument : Rat := ((9374415356330853362669822090690711841808241 : Rat) / 1710164143745326980421736428247106025000000)
def q11EdgeS003G034082E0AtanArgument : Rat := ((2999328586988433650329 : Rat) / 615177522025000000000)
theorem q11EdgeS003G034082E0U_exact : q11EdgeS003G034082X = q11EdgeS003G034082E0U := by
  have hBridge1 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082E0U = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2999328586988433650329 : Int) * 1307732443485794605000 = (2999328586988433650329 : Int) * 1307732443485794605000 := rfl
  have hBridge6 : q11EdgeS003G034082X = q11EdgeS003G034082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G034082E0LogArgument_exact : q11EdgeS003G034082E0U ^ 2 + q11EdgeS003G034082Y ^ 2 = q11EdgeS003G034082E0LogArgument := by
  have hBridge1 : q11EdgeS003G034082E0U = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hInt2 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2999328586988433650329 : Int) * (2999328586988433650329 : Int) * (1710164143745326980421736428247106025000000 : Int) = (8995971972726034002569197090690711841808241 : Int) * 1307732443485794605000 * 1307732443485794605000 := rfl
  have hBridge6 : (q11EdgeS003G034082E0U * q11EdgeS003G034082E0U) = N3.frac (8995971972726034002569197090690711841808241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0U ^ 2) = (q11EdgeS003G034082E0U * q11EdgeS003G034082E0U) := pow_two q11EdgeS003G034082E0U
  have hBridge8 : (q11EdgeS003G034082E0U ^ 2) = N3.frac (8995971972726034002569197090690711841808241) (1710164143745326980421736428247106025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8995971972726034002569197090690711841808241 : Int) * 68406565749813079216869457129884241 + (15137735344192774404025000000000000 : Int) * 1710164143745326980421736428247106025000000) * (1710164143745326980421736428247106025000000 : Int) = (9374415356330853362669822090690711841808241 : Int) * 1710164143745326980421736428247106025000000 * 68406565749813079216869457129884241 := rfl
  have hBridge21 : ((q11EdgeS003G034082E0U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = N3.frac (9374415356330853362669822090690711841808241) (1710164143745326980421736428247106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G034082E0LogArgument = N3.frac (9374415356330853362669822090690711841808241) (1710164143745326980421736428247106025000000) := rfl
  have hInt23 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9374415356330853362669822090690711841808241 : Int) * 1710164143745326980421736428247106025000000 = (9374415356330853362669822090690711841808241 : Int) * 1710164143745326980421736428247106025000000 := rfl
  have hBridge26 : ((q11EdgeS003G034082E0U ^ 2) + (q11EdgeS003G034082Y ^ 2)) = q11EdgeS003G034082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G034082E0AtanArgument_exact : q11EdgeS003G034082E0U / q11EdgeS003G034082Y = q11EdgeS003G034082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G034082E0U = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
  have hBridge2 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := rfl
  have hInt3 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (123035504405000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2999328586988433650329 : Int) * 261546488697158921 * (615177522025000000000 : Int) = (2999328586988433650329 : Int) * 1307732443485794605000 * (123035504405000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G034082E0U / q11EdgeS003G034082Y) = N3.frac (2999328586988433650329) (615177522025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G034082E0AtanArgument = N3.frac (2999328586988433650329) (615177522025000000000) := rfl
  have hInt10 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2999328586988433650329 : Int) * 615177522025000000000 = (2999328586988433650329 : Int) * 615177522025000000000 := rfl
  have hBridge13 : (q11EdgeS003G034082E0U / q11EdgeS003G034082Y) = q11EdgeS003G034082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G034082E0LogK : Int := 3
def q11EdgeS003G034082E0LogDown : Rat := ((753383726759 : Rat) / 1099511627776)
def q11EdgeS003G034082E0LogUp : Rat := ((94172965845 : Rat) / 137438953472)
def q11EdgeS003G034082E0LogY : Rat := ((-346127901017 : Rat) / 1852895354535)
theorem q11EdgeS003G034082E0LogK_exact : logRed q11EdgeS003G034082E0LogArgument = q11EdgeS003G034082E0LogK := by
  have hBridge1 : q11EdgeS003G034082E0LogArgument = N3.frac (9374415356330853362669822090690711841808241) (1710164143745326980421736428247106025000000) := rfl
  have hInt2 : (1710164143745326980421736428247106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (790168525776314235142498503423401033225361 : Int) * 9374415356330853362669822090690711841808241 + (-4331378358748864697509819345726409735003468 : Int) * 1710164143745326980421736428247106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G034082E0LogArgument.num = (9374415356330853362669822090690711841808241 : Int) ∧ q11EdgeS003G034082E0LogArgument.den = (1710164143745326980421736428247106025000000 : Nat) := N3.canonical hInt2 (790168525776314235142498503423401033225361) (-4331378358748864697509819345726409735003468) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9374415356330853362669822090690711841808241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9374415356330853362669822090690711841808241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9374415356330853362669822090690711841808241 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9374415356330853362669822090690711841808241 : Int) * 1 * (6840656574981307921686945712988424100000000 : Int) = (9374415356330853362669822090690711841808241 : Int) * 1710164143745326980421736428247106025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G034082E0LogArgument / pow2z (2 : Int)) = N3.frac (9374415356330853362669822090690711841808241) (6840656574981307921686945712988424100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6840656574981307921686945712988424100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6840656574981307921686945712988424099999999 rfl
  have hInt41 : (4 : Int) * 6840656574981307921686945712988424100000000 < (9374415356330853362669822090690711841808241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 760619769067328401261683420118439125424722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G034082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G034082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G034082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9374415356330853362669822090690711841808241 : Int) - (Nat.log2 1710164143745326980421736428247106025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G034082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G034082E0LogDown_exact : rdn (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK) = q11EdgeS003G034082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogArgument = N3.frac (9374415356330853362669822090690711841808241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13681313149962615843373891425976848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9374415356330853362669822090690711841808241 : Int) * 1 * (13681313149962615843373891425976848200000000 : Int) = (9374415356330853362669822090690711841808241 : Int) * 1710164143745326980421736428247106025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK) = N3.frac (9374415356330853362669822090690711841808241) (13681313149962615843373891425976848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13681313149962615843373891425976848200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753383726759 : Int) * 13681313149962615843373891425976848200000000 ≤ (9374415356330853362669822090690711841808241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11918681990979201424993394381917089361302016 rfl
  have hInt18 : (9374415356330853362669822090690711841808241 : Int) * 1099511627776 < ((753383726759 : Int)+1) * 13681313149962615843373891425976848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1762631158983414418380497044059758838697983 rfl
  have hBridge19 : (rdn (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK)) = N3.frac (753383726759) 1099511627776 := root129_rdn_cert (753383726759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082E0LogDown = N3.frac (753383726759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753383726759 : Int) * 1099511627776 = (753383726759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK)) = q11EdgeS003G034082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082E0LogUp_exact : rup (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK) = q11EdgeS003G034082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G034082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G034082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G034082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogArgument = N3.frac (9374415356330853362669822090690711841808241) (1710164143745326980421736428247106025000000) := rfl
  have hInt10 : (1710164143745326980421736428247106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13681313149962615843373891425976848200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9374415356330853362669822090690711841808241 : Int) * 1 * (13681313149962615843373891425976848200000000 : Int) = (9374415356330853362669822090690711841808241 : Int) * 1710164143745326980421736428247106025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK) = N3.frac (9374415356330853362669822090690711841808241) (13681313149962615843373891425976848200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13681313149962615843373891425976848200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753383726760 : Int)-1) * 13681313149962615843373891425976848200000000 < (9374415356330853362669822090690711841808241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11918681990979201424993394381917089361302015 rfl
  have hInt18 : (9374415356330853362669822090690711841808241 : Int) * 1099511627776 ≤ (753383726760 : Int) * 13681313149962615843373891425976848200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762631158983414418380497044059758838697984 rfl
  have hBridge19 : (rup (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK)) = N3.frac (753383726760) 1099511627776 := root129_rup_cert (753383726760 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G034082E0LogUp = N3.frac (94172965845) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753383726760 : Int) * 137438953472 = (94172965845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G034082E0LogArgument / pow2z q11EdgeS003G034082E0LogK)) = q11EdgeS003G034082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G034082E0LogY_exact : logCoordinate q11EdgeS003G034082E0LogDown = q11EdgeS003G034082E0LogY := by
  have hBridge1 : q11EdgeS003G034082E0LogDown = N3.frac (753383726759) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753383726759 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346127901017 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G034082E0LogDown - (1 : Rat)) = N3.frac (-346127901017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753383726759 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852895354535 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G034082E0LogDown + (1 : Rat)) = N3.frac (1852895354535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346127901017 : Int) * 1099511627776 * (1852895354535 : Int) = (-346127901017 : Int) * 1099511627776 * (1852895354535 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G034082E0LogDown - (1 : Rat)) / (q11EdgeS003G034082E0LogDown + (1 : Rat))) = N3.frac (-346127901017) (1852895354535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G034082E0LogDown = ((q11EdgeS003G034082E0LogDown - (1 : Rat)) / (q11EdgeS003G034082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G034082E0LogDown = N3.frac (-346127901017) (1852895354535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt23 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346127901017 : Int) * 1852895354535 = (-346127901017 : Int) * 1852895354535 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G034082E0LogDown = q11EdgeS003G034082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G034082E0LogH0 : Rat := ((37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068 : Rat) / 36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125)
def q11EdgeS003G034082E0LogH1 : Rat := ((3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287 : Rat) / 10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125)
def q11EdgeS003G034082E0LogH2 : Rat := ((639165173940997522735363891390547354764611796636871611646726981230668445408 : Rat) / 3115990178038225028060165170915466468205587397132810684992513556052180828125)
def q11EdgeS003G034082E0LogH3 : Rat := ((133276589385613054779170189266384518008105344533847 : Rat) / 907599598506982841464855943980753207576821952798125)
def q11EdgeS003G034082E0LogH4 : Rat := ((4315963762021458238048564 : Rat) / 37765433143431216795728475)
def q11EdgeS003G034082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082E0LogP1 : Rat := ((119804523862434149634289 : Rat) / 3433221194857383345066225)
def q11EdgeS003G034082E0LogP2 : Rat := ((14353123937904553575485898633713189272444535521 : Rat) / 11787007772817958980063064207542249449049635750625)
def q11EdgeS003G034082E0LogP3 : Rat := ((1719569179319160898621303714586989992102006880785898735183478620079569 : Rat) / 40467404909587338026755391830070993093579057105620917986915760468210140625)
def q11EdgeS003G034082E0LogP4 : Rat := ((206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441 : Rat) / 138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625)
def q11EdgeS003G034082E0LogP5 : Rat := ((24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449 : Rat) / 476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625)
def q11EdgeS003G034082E0LogP6 : Rat := ((2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761 : Rat) / 1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625)
theorem q11EdgeS003G034082E0LogH6_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 6 0 = q11EdgeS003G034082E0LogH6 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G034082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G034082E0LogH5_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 5 1 = q11EdgeS003G034082E0LogH5 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119804523862434149634289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3433221194857383345066225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH6)) = q11EdgeS003G034082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 5 0 q11EdgeS003G034082E0LogH6 q11EdgeS003G034082E0LogH5 q11EdgeS003G034082E0LogH6_exact hBridge32
theorem q11EdgeS003G034082E0LogH4_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 4 2 = q11EdgeS003G034082E0LogH4 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH4 = N3.frac (4315963762021458238048564) (37765433143431216795728475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37765433143431216795728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119804523862434149634289 : Int) * (1 : Int) * (37765433143431216795728475 : Int) = (119804523862434149634289 : Int) * 3433221194857383345066225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH5) = N3.frac (119804523862434149634289) (37765433143431216795728475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37765433143431216795728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37765433143431216795728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37765433143431216795728475 + (119804523862434149634289 : Int) * 9) * (37765433143431216795728475 : Int) = (4315963762021458238048564 : Int) * 9 * 37765433143431216795728475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH5)) = N3.frac (4315963762021458238048564) (37765433143431216795728475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37765433143431216795728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37765433143431216795728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4315963762021458238048564 : Int) * 37765433143431216795728475 = (4315963762021458238048564 : Int) * 37765433143431216795728475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH5)) = q11EdgeS003G034082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 4 1 q11EdgeS003G034082E0LogH5 q11EdgeS003G034082E0LogH4 q11EdgeS003G034082E0LogH5_exact hBridge32
theorem q11EdgeS003G034082E0LogH3_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 3 3 = q11EdgeS003G034082E0LogH3 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH3 = N3.frac (133276589385613054779170189266384518008105344533847) (907599598506982841464855943980753207576821952798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E0LogH4 = N3.frac (4315963762021458238048564) (37765433143431216795728475) := rfl
  have hInt19 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37765433143431216795728475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129657085500997548780693706282964743939545993256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119804523862434149634289 : Int) * (4315963762021458238048564 : Int) * (129657085500997548780693706282964743939545993256875 : Int) = (517071983516500856925211854774253438365621610996 : Int) * 3433221194857383345066225 * 37765433143431216795728475 := rfl
  have hBridge23 : ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH4) = N3.frac (517071983516500856925211854774253438365621610996) (129657085500997548780693706282964743939545993256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129657085500997548780693706282964743939545993256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907599598506982841464855943980753207576821952798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129657085500997548780693706282964743939545993256875 + (517071983516500856925211854774253438365621610996 : Int) * 7) * (907599598506982841464855943980753207576821952798125 : Int) = (133276589385613054779170189266384518008105344533847 : Int) * 7 * 129657085500997548780693706282964743939545993256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH4)) = N3.frac (133276589385613054779170189266384518008105344533847) (907599598506982841464855943980753207576821952798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907599598506982841464855943980753207576821952798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907599598506982841464855943980753207576821952798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133276589385613054779170189266384518008105344533847 : Int) * 907599598506982841464855943980753207576821952798125 = (133276589385613054779170189266384518008105344533847 : Int) * 907599598506982841464855943980753207576821952798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH4)) = q11EdgeS003G034082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 3 2 q11EdgeS003G034082E0LogH4 q11EdgeS003G034082E0LogH3 q11EdgeS003G034082E0LogH4_exact hBridge32
theorem q11EdgeS003G034082E0LogH2_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 2 4 = q11EdgeS003G034082E0LogH2 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH2 = N3.frac (639165173940997522735363891390547354764611796636871611646726981230668445408) (3115990178038225028060165170915466468205587397132810684992513556052180828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E0LogH3 = N3.frac (133276589385613054779170189266384518008105344533847) (907599598506982841464855943980753207576821952798125) := rfl
  have hInt19 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907599598506982841464855943980753207576821952798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119804523862434149634289 : Int) * (133276589385613054779170189266384518008105344533847 : Int) * (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) = (15967138333352517123330857207454061123494317210309474648224270020232279783 : Int) * 3433221194857383345066225 * 907599598506982841464855943980753207576821952798125 := rfl
  have hBridge23 : ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH3) = N3.frac (15967138333352517123330857207454061123494317210309474648224270020232279783) (3115990178038225028060165170915466468205587397132810684992513556052180828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3115990178038225028060165170915466468205587397132810684992513556052180828125 + (15967138333352517123330857207454061123494317210309474648224270020232279783 : Int) * 5) * (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) = (639165173940997522735363891390547354764611796636871611646726981230668445408 : Int) * 5 * 3115990178038225028060165170915466468205587397132810684992513556052180828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH3)) = N3.frac (639165173940997522735363891390547354764611796636871611646726981230668445408) (3115990178038225028060165170915466468205587397132810684992513556052180828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639165173940997522735363891390547354764611796636871611646726981230668445408 : Int) * 3115990178038225028060165170915466468205587397132810684992513556052180828125 = (639165173940997522735363891390547354764611796636871611646726981230668445408 : Int) * 3115990178038225028060165170915466468205587397132810684992513556052180828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH3)) = q11EdgeS003G034082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 2 3 q11EdgeS003G034082E0LogH3 q11EdgeS003G034082E0LogH2 q11EdgeS003G034082E0LogH3_exact hBridge32
theorem q11EdgeS003G034082E0LogH1_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 1 5 = q11EdgeS003G034082E0LogH1 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH1 = N3.frac (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287) (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E0LogH2 = N3.frac (639165173940997522735363891390547354764611796636871611646726981230668445408) (3115990178038225028060165170915466468205587397132810684992513556052180828125) := rfl
  have hInt19 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3115990178038225028060165170915466468205587397132810684992513556052180828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119804523862434149634289 : Int) * (639165173940997522735363891390547354764611796636871611646726981230668445408 : Int) * (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) = (76574879333451111619148539984711420121512455433091368899749652787378316446058303998420895361394912 : Int) * 3433221194857383345066225 * 3115990178038225028060165170915466468205587397132810684992513556052180828125 := rfl
  have hBridge23 : ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH2) = N3.frac (76574879333451111619148539984711420121512455433091368899749652787378316446058303998420895361394912) (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 + (76574879333451111619148539984711420121512455433091368899749652787378316446058303998420895361394912 : Int) * 3) * (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) = (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287 : Int) * 3 * 10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH2)) = N3.frac (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287) (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287 : Int) * 10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 = (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287 : Int) * 10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH2)) = q11EdgeS003G034082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 1 4 q11EdgeS003G034082E0LogH2 q11EdgeS003G034082E0LogH1 q11EdgeS003G034082E0LogH2_exact hBridge32
theorem q11EdgeS003G034082E0LogH0_exact : hsum (q11EdgeS003G034082E0LogY ^ 2) 0 6 = q11EdgeS003G034082E0LogH0 := by
  have hBridge1 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt2 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge6 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge8 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G034082E0LogH0 = N3.frac (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068) (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G034082E0LogH1 = N3.frac (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287) (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125) := rfl
  have hInt19 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119804523862434149634289 : Int) * (3642536053402872975124921584614423616459856986181418006768563963352844032878963065485833646517254287 : Int) * (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) = (436392297529681207343177955090949972327591426648239669564300803213225107833963384771956683433821077457359053641229467446943 : Int) * 3433221194857383345066225 * 10697883522208265590517319133889136589015033592244979913606442931696397149298714284462238253467578125 := rfl
  have hBridge23 : ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH1) = N3.frac (436392297529681207343177955090949972327591426648239669564300803213225107833963384771956683433821077457359053641229467446943) (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 + (436392297529681207343177955090949972327591426648239669564300803213225107833963384771956683433821077457359053641229467446943 : Int) * 1) * (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) = (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068 : Int) * 1 * 36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH1)) = N3.frac (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068) (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068 : Int) * 36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 = (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068 : Int) * 36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G034082E0LogY ^ 2) * q11EdgeS003G034082E0LogH1)) = q11EdgeS003G034082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 0 5 q11EdgeS003G034082E0LogH1 q11EdgeS003G034082E0LogH0 q11EdgeS003G034082E0LogH1_exact hBridge32
theorem q11EdgeS003G034082E0LogP0_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G034082E0LogP0 := by
  have hBridge1 : q11EdgeS003G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G034082E0LogP1_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G034082E0LogP1 := by
  have hBridge1 : q11EdgeS003G034082E0LogP1 = N3.frac (119804523862434149634289) (3433221194857383345066225) := rfl
  have hBridge2 : q11EdgeS003G034082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt4 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge8 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge10 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119804523862434149634289 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1 * 3433221194857383345066225 := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogP0 * (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119804523862434149634289 : Int) * 3433221194857383345066225 = (119804523862434149634289 : Int) * 3433221194857383345066225 := rfl
  have hBridge19 : (q11EdgeS003G034082E0LogP0 * (q11EdgeS003G034082E0LogY ^ 2)) = q11EdgeS003G034082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 0 q11EdgeS003G034082E0LogP0 q11EdgeS003G034082E0LogP1 q11EdgeS003G034082E0LogP0_exact hBridge19
theorem q11EdgeS003G034082E0LogP2_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G034082E0LogP2 := by
  have hBridge1 : q11EdgeS003G034082E0LogP2 = N3.frac (14353123937904553575485898633713189272444535521) (11787007772817958980063064207542249449049635750625) := rfl
  have hBridge2 : q11EdgeS003G034082E0LogP1 = N3.frac (119804523862434149634289) (3433221194857383345066225) := rfl
  have hBridge3 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt4 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge8 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge10 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge9.trans hBridge8
  have hInt11 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11787007772817958980063064207542249449049635750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119804523862434149634289 : Int) * (119804523862434149634289 : Int) * (11787007772817958980063064207542249449049635750625 : Int) = (14353123937904553575485898633713189272444535521 : Int) * 3433221194857383345066225 * 3433221194857383345066225 := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogP1 * (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (14353123937904553575485898633713189272444535521) (11787007772817958980063064207542249449049635750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11787007772817958980063064207542249449049635750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11787007772817958980063064207542249449049635750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14353123937904553575485898633713189272444535521 : Int) * 11787007772817958980063064207542249449049635750625 = (14353123937904553575485898633713189272444535521 : Int) * 11787007772817958980063064207542249449049635750625 := rfl
  have hBridge19 : (q11EdgeS003G034082E0LogP1 * (q11EdgeS003G034082E0LogY ^ 2)) = q11EdgeS003G034082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 1 q11EdgeS003G034082E0LogP1 q11EdgeS003G034082E0LogP2 q11EdgeS003G034082E0LogP1_exact hBridge19
theorem q11EdgeS003G034082E0LogP3_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G034082E0LogP3 := by
  have hBridge1 : q11EdgeS003G034082E0LogP3 = N3.frac (1719569179319160898621303714586989992102006880785898735183478620079569) (40467404909587338026755391830070993093579057105620917986915760468210140625) := rfl
  have hBridge2 : q11EdgeS003G034082E0LogP2 = N3.frac (14353123937904553575485898633713189272444535521) (11787007772817958980063064207542249449049635750625) := rfl
  have hBridge3 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt4 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge8 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge10 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge9.trans hBridge8
  have hInt11 : (11787007772817958980063064207542249449049635750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40467404909587338026755391830070993093579057105620917986915760468210140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14353123937904553575485898633713189272444535521 : Int) * (119804523862434149634289 : Int) * (40467404909587338026755391830070993093579057105620917986915760468210140625 : Int) = (1719569179319160898621303714586989992102006880785898735183478620079569 : Int) * 11787007772817958980063064207542249449049635750625 * 3433221194857383345066225 := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogP2 * (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (1719569179319160898621303714586989992102006880785898735183478620079569) (40467404909587338026755391830070993093579057105620917986915760468210140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40467404909587338026755391830070993093579057105620917986915760468210140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40467404909587338026755391830070993093579057105620917986915760468210140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1719569179319160898621303714586989992102006880785898735183478620079569 : Int) * 40467404909587338026755391830070993093579057105620917986915760468210140625 = (1719569179319160898621303714586989992102006880785898735183478620079569 : Int) * 40467404909587338026755391830070993093579057105620917986915760468210140625 := rfl
  have hBridge19 : (q11EdgeS003G034082E0LogP2 * (q11EdgeS003G034082E0LogY ^ 2)) = q11EdgeS003G034082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 2 q11EdgeS003G034082E0LogP2 q11EdgeS003G034082E0LogP3 q11EdgeS003G034082E0LogP2_exact hBridge19
theorem q11EdgeS003G034082E0LogP4_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G034082E0LogP4 := by
  have hBridge1 : q11EdgeS003G034082E0LogP4 = N3.frac (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441) (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625) := rfl
  have hBridge2 : q11EdgeS003G034082E0LogP3 = N3.frac (1719569179319160898621303714586989992102006880785898735183478620079569) (40467404909587338026755391830070993093579057105620917986915760468210140625) := rfl
  have hBridge3 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt4 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge8 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge10 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge9.trans hBridge8
  have hInt11 : (40467404909587338026755391830070993093579057105620917986915760468210140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1719569179319160898621303714586989992102006880785898735183478620079569 : Int) * (119804523862434149634289 : Int) * (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 : Int) = (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441 : Int) * 40467404909587338026755391830070993093579057105620917986915760468210140625 * 3433221194857383345066225 := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogP3 * (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441) (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441 : Int) * 138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 = (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441 : Int) * 138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 := rfl
  have hBridge19 : (q11EdgeS003G034082E0LogP3 * (q11EdgeS003G034082E0LogY ^ 2)) = q11EdgeS003G034082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 3 q11EdgeS003G034082E0LogP3 q11EdgeS003G034082E0LogP4 q11EdgeS003G034082E0LogP3_exact hBridge19
theorem q11EdgeS003G034082E0LogP5_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G034082E0LogP5 := by
  have hBridge1 : q11EdgeS003G034082E0LogP5 = N3.frac (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449) (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625) := rfl
  have hBridge2 : q11EdgeS003G034082E0LogP4 = N3.frac (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441) (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625) := rfl
  have hBridge3 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt4 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge8 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge10 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge9.trans hBridge8
  have hInt11 : (138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206012166776848719123029393341933067595532413826950783618080842844277651499397873253430741441 : Int) * (119804523862434149634289 : Int) * (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 : Int) = (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449 : Int) * 138933552236470981695030118621936838818377059639545193683200557554498664276606679018990107187890625 * 3433221194857383345066225 := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogP4 * (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449) (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449 : Int) * 476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 = (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449 : Int) * 476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 := rfl
  have hBridge19 : (q11EdgeS003G034082E0LogP4 * (q11EdgeS003G034082E0LogY ^ 2)) = q11EdgeS003G034082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 4 q11EdgeS003G034082E0LogP4 q11EdgeS003G034082E0LogP5 q11EdgeS003G034082E0LogP4_exact hBridge19
theorem q11EdgeS003G034082E0LogP6_exact : (q11EdgeS003G034082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G034082E0LogP6 := by
  have hBridge1 : q11EdgeS003G034082E0LogP6 = N3.frac (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761) (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625) := rfl
  have hBridge2 : q11EdgeS003G034082E0LogP5 = N3.frac (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449) (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625) := rfl
  have hBridge3 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hInt4 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge8 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge10 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge9.trans hBridge8
  have hInt11 : (476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24681189550568736106204364015640145413873019809750300208705181120822125619381812609797534215509318096153200266870449 : Int) * (119804523862434149634289 : Int) * (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 : Int) = (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761 : Int) * 476989616215077587879802043499146612103190404688452297489763849162125869032747770309507678222159167844601077405158681640625 * 3433221194857383345066225 := rfl
  have hBridge15 : (q11EdgeS003G034082E0LogP5 * (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761) (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761 : Int) * 1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 = (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761 : Int) * 1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 := rfl
  have hBridge19 : (q11EdgeS003G034082E0LogP5 * (q11EdgeS003G034082E0LogY ^ 2)) = q11EdgeS003G034082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0LogY ^ 2) 5 q11EdgeS003G034082E0LogP5 q11EdgeS003G034082E0LogP6 q11EdgeS003G034082E0LogP5_exact hBridge19
def q11EdgeS003G034082E0LogPositive : QI := ⟨((1870703421971 : Rat) / 1099511627776), ((1870703423511 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082E0LogPositive_exact : logPos q11EdgeS003G034082E0LogArgument q11EdgeS003G034082E0LogK = q11EdgeS003G034082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G034082E0LogArgument q11EdgeS003G034082E0LogK q11EdgeS003G034082E0LogDown q11EdgeS003G034082E0LogUp q11EdgeS003G034082E0LogY q11EdgeS003G034082E0LogH0 q11EdgeS003G034082E0LogP6 q11EdgeS003G034082E0LogPositive
    q11EdgeS003G034082E0LogDown_exact q11EdgeS003G034082E0LogUp_exact q11EdgeS003G034082E0LogY_exact q11EdgeS003G034082E0LogH0_exact q11EdgeS003G034082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E0LogDown = N3.frac (753383726759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082E0LogUp = N3.frac (94172965845) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G034082E0LogY = N3.frac (-346127901017) (1852895354535) := rfl
  have hBridge7 : q11EdgeS003G034082E0LogH0 = N3.frac (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068) (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125) := rfl
  have hBridge8 : q11EdgeS003G034082E0LogP6 = N3.frac (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761) (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753383726759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753383726758 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G034082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852895354535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852895354534 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346127901017 : Int) * 1 < (0 : Int) * 1852895354535 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346127901016 rfl
  have hBridge16 : q11EdgeS003G034082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G034082E0LogY) = N3.frac (346127901017) (1852895354535) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346127901017) (1852895354535))
  have hInt18 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346127901017 : Int) * (37164592746090655474087935304525239104273252587659066576276117188696917023355541698604047906540077001491642013838447953775068 : Int) * (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) = (-12863702479355982611643758079438611712862150113381896511655912970750378806673069214252837940870429839315857228318672857573162928186444156 : Int) * 1852895354535 * 36728200448560974266744757349434289131945661161010826906711816385483691915521578313832091223106255924034282960197218486328125 := rfl
  have hBridge22 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0) = N3.frac (-12863702479355982611643758079438611712862150113381896511655912970750378806673069214252837940870429839315857228318672857573162928186444156) (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12863702479355982611643758079438611712862150113381896511655912970750378806673069214252837940870429839315857228318672857573162928186444156 : Int) * (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) = (-25727404958711965223287516158877223425724300226763793023311825941500757613346138428505675881740859678631714456637345715146325856372888312 : Int) * 1 * 68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) = N3.frac (-25727404958711965223287516158877223425724300226763793023311825941500757613346138428505675881740859678631714456637345715146325856372888312) (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3034321555245916310849377713317432671280561283646774382639728346455819078814800192374411966033793740184662120679684670751058619025112644328451369521614990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346127901017 : Int) * (2956918162464372529924138600012759516942786068242888293712970596904583568582614331459975414465549078471931826743262156916732820635891225761 : Int) * (3034321555245916310849377713317432671280561283646774382639728346455819078814800192374411966033793740184662120679684670751058619025112644328451369521614990234375 : Int) = (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * 1852895354535 * 1637610860116493389775671999330539716836443929655013253530072943243631261314856460895936684104000195031533343861908313568440018478235784082275390625 := rfl
  have hBridge32 : ((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) = N3.frac (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937) (3034321555245916310849377713317432671280561283646774382639728346455819078814800192374411966033793740184662120679684670751058619025112644328451369521614990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852895354535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346127901017 : Int) * (-346127901017 : Int) * (3433221194857383345066225 : Int) = (119804523862434149634289 : Int) * 1852895354535 * 1852895354535 := rfl
  have hBridge37 : (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) = N3.frac (119804523862434149634289) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G034082E0LogY ^ 2) = (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogY) := pow_two q11EdgeS003G034082E0LogY
  have hBridge39 : (q11EdgeS003G034082E0LogY ^ 2) = N3.frac (119804523862434149634289) (3433221194857383345066225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3433221194857383345066225 - (119804523862434149634289 : Int) * 1) * (3433221194857383345066225 : Int) = (3313416670994949195431936 : Int) * 1 * 3433221194857383345066225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2)) = N3.frac (3313416670994949195431936) (3433221194857383345066225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3034321555245916310849377713317432671280561283646774382639728346455819078814800192374411966033793740184662120679684670751058619025112644328451369521614990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3433221194857383345066225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2928436898085963470366084416898801155904997780308988938431182047160702247187507931481064737360555575297010606212897351890904743464710875698658122137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3313416670994949195431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * 3433221194857383345066225 * (2928436898085963470366084416898801155904997780308988938431182047160702247187507931481064737360555575297010606212897351890904743464710875698658122137600000000000 : Int) = (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * 3034321555245916310849377713317432671280561283646774382639728346455819078814800192374411966033793740184662120679684670751058619025112644328451369521614990234375 * (3313416670994949195431936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))) = N3.frac (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937) (2928436898085963470366084416898801155904997780308988938431182047160702247187507931481064737360555575297010606212897351890904743464710875698658122137600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2928436898085963470366084416898801155904997780308988938431182047160702247187507931481064737360555575297010606212897351890904743464710875698658122137600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * (1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 : Int) = (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * 1 * 2928436898085963470366084416898801155904997780308988938431182047160702247187507931481064737360555575297010606212897351890904743464710875698658122137600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2)))) = N3.frac (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937) (1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G034082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G034082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G034082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G034082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((94172965845 : Int) * 1099511627776 - (753383726759 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G034082E0LogUp - q11EdgeS003G034082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753383726759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753383726759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753383726759 : Int) = (1 : Int) * 1099511627776 * (753383726759 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G034082E0LogUp - q11EdgeS003G034082E0LogDown) / q11EdgeS003G034082E0LogDown) = N3.frac (1) (753383726759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22548964115261918721818850010120768900468482908379214825920101763137407303343811072404198477676277929786981667839309609559966524678273742879667540459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25727404958711965223287516158877223425724300226763793023311825941500757613346138428505675881740859678631714456637345715146325856372888312 : Int) * 1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 - (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * 68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875) * (22548964115261918721818850010120768900468482908379214825920101763137407303343811072404198477676277929786981667839309609559966524678273742879667540459520000000000 : Int) = (-8524561264924901722966022908103808329170733400298345730091278850097776921834487291337027828568193389976248531886318768409319627094894887227492116186604883476833 : Int) * 68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 * 1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) = N3.frac (-8524561264924901722966022908103808329170733400298345730091278850097776921834487291337027828568193389976248531886318768409319627094894887227492116186604883476833) (22548964115261918721818850010120768900468482908379214825920101763137407303343811072404198477676277929786981667839309609559966524678273742879667540459520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G034082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22548964115261918721818850010120768900468482908379214825920101763137407303343811072404198477676277929786981667839309609559966524678273742879667540459520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1101023638440523375088811035650428168968187642010703848921879968903193715983584525019736253792787008290379964249966289529295240462806335101546266624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8524561264924901722966022908103808329170733400298345730091278850097776921834487291337027828568193389976248531886318768409319627094894887227492116186604883476833 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 22548964115261918721818850010120768900468482908379214825920101763137407303343811072404198477676277929786981667839309609559966524678273742879667540459520000000000) * (1101023638440523375088811035650428168968187642010703848921879968903193715983584525019736253792787008290379964249966289529295240462806335101546266624000000000000000000000 : Int) = (1873275949130792974265004509278741322901568261264537805990125781260323441068277474902647840103745123526610153178886847232481576992807295890585071329936431523733343666499 : Int) * 22548964115261918721818850010120768900468482908379214825920101763137407303343811072404198477676277929786981667839309609559966524678273742879667540459520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogK : Rat) * L2.lo)) = N3.frac (1873275949130792974265004509278741322901568261264537805990125781260323441068277474902647840103745123526610153178886847232481576992807295890585071329936431523733343666499) (1101023638440523375088811035650428168968187642010703848921879968903193715983584525019736253792787008290379964249966289529295240462806335101546266624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25727404958711965223287516158877223425724300226763793023311825941500757613346138428505675881740859678631714456637345715146325856372888312 : Int) * 1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 + (1023471877052837859826596115864205381017397390680981046440471110174421108019967764306663999355385121389888384939763837320956819652094973187782208498937 : Int) * 68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875) * (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 : Int) = (-14207602055669946516231028042407746600922012774937510161861771032885444547437195273870034479871570349717311321796260853774322396015708069904944903338188102849289 : Int) * 68053511991568932444545038829332594042822153231286135840285308392654627559271068119250680161297927854339946753029134440745807222216796875 * 1464218449042981735183042208449400577952498890154494469215591023580351123593753965740532368680277787648505303106448675945452371732355437849329061068800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) = N3.frac (-14207602055669946516231028042407746600922012774937510161861771032885444547437195273870034479871570349717311321796260853774322396015708069904944903338188102849289) (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753383726759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14207602055669946516231028042407746600922012774937510161861771032885444547437195273870034479871570349717311321796260853774322396015708069904944903338188102849289 : Int) * 753383726759 + (1 : Int) * 37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000) * (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 : Int) = (-14207602055620062764400545714074271737925356370983032837629634554600262445445818044730385705186357353566948765201580103187332909703910225959380445149388102849289 : Int) * 37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 * 753383726759 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogUp - q11EdgeS003G034082E0LogDown) / q11EdgeS003G034082E0LogDown)) = N3.frac (-14207602055620062764400545714074271737925356370983032837629634554600262445445818044730385705186357353566948765201580103187332909703910225959380445149388102849289) (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G034082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (367007879480174458362937011883476056322729214003567949640626656301064571994528175006578751264262336096793321416655429843098413487602111700515422208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14207602055620062764400545714074271737925356370983032837629634554600262445445818044730385705186357353566948765201580103187332909703910225959380445149388102849289 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000) * (367007879480174458362937011883476056322729214003567949640626656301064571994528175006578751264262336096793321416655429843098413487602111700515422208000000000000000000000 : Int) = (624425316890486721636403559928933159759197495417262737644737623148993834181690746350820904828956877292940556726920608261840877654439454757808040519337645843130818374207 : Int) * 37581606858769864536364750016867948167447471513965358043200169605229012172239685120673664129460463216311636113065516015933277541130456238132779234099200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogUp - q11EdgeS003G034082E0LogDown) / q11EdgeS003G034082E0LogDown)) + ((q11EdgeS003G034082E0LogK : Rat) * L2.hi)) = N3.frac (624425316890486721636403559928933159759197495417262737644737623148993834181690746350820904828956877292940556726920608261840877654439454757808040519337645843130818374207) (367007879480174458362937011883476056322729214003567949640626656301064571994528175006578751264262336096793321416655429843098413487602111700515422208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1101023638440523375088811035650428168968187642010703848921879968903193715983584525019736253792787008290379964249966289529295240462806335101546266624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1870703421971 : Int) * 1101023638440523375088811035650428168968187642010703848921879968903193715983584525019736253792787008290379964249966289529295240462806335101546266624000000000000000000000 ≤ (1873275949130792974265004509278741322901568261264537805990125781260323441068277474902647840103745123526610153178886847232481576992807295890585071329936431523733343666499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 781419724926404764004516235818532218692802020073424254798391372036325769504037522904589516599977610857996072456106233557908124226132624087129387360808671319535569076224 rfl
  have hInt115 : (1873275949130792974265004509278741322901568261264537805990125781260323441068277474902647840103745123526610153178886847232481576992807295890585071329936431523733343666499 : Int) * 1099511627776 < ((1870703421971 : Int)+1) * 1101023638440523375088811035650428168968187642010703848921879968903193715983584525019736253792787008290379964249966289529295240462806335101546266624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319603913514118611084294799831895950275385621937279594123488596866867946479547002115146737192809397432383891793860055971387116236673711014416879263191328680464430923775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogK : Rat) * L2.lo))) = N3.frac (1870703421971) 1099511627776 := root129_rdn_cert (1870703421971 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (367007879480174458362937011883476056322729214003567949640626656301064571994528175006578751264262336096793321416655429843098413487602111700515422208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1870703423511 : Int)-1) * 367007879480174458362937011883476056322729214003567949640626656301064571994528175006578751264262336096793321416655429843098413487602111700515422208000000000000000000000 < (624425316890486721636403559928933159759197495417262737644737623148993834181690746350820904828956877292940556726920608261840877654439454757808040519337645843130818374207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95843603749658366994253603895176310530856250403936304813861509961495484068138259859262161449446813383028968381873159022360434735798321099216076256566058735348463173631 rfl
  have hInt119 : (624425316890486721636403559928933159759197495417262737644737623148993834181690746350820904828956877292940556726920608261840877654439454757808040519337645843130818374207 : Int) * 1099511627776 ≤ (1870703423511 : Int) * 367007879480174458362937011883476056322729214003567949640626656301064571994528175006578751264262336096793321416655429843098413487602111700515422208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271164275730516091368683407988299745791872963599631644826765146339569087926389915147316589814815522713764353034782270820737978751803790601299345951433941264651536826368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogUp - q11EdgeS003G034082E0LogDown) / q11EdgeS003G034082E0LogDown)) + ((q11EdgeS003G034082E0LogK : Rat) * L2.hi))) = N3.frac (1870703423511) 1099511627776 := root129_rup_cert (1870703423511 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G034082E0LogPositive.lo = N3.frac (1870703421971) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G034082E0LogPositive.hi = N3.frac (1870703423511) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1870703421971 : Int) * 1099511627776 = (1870703421971 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogK : Rat) * L2.lo))) = q11EdgeS003G034082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1870703423511 : Int) * 1099511627776 = (1870703423511 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G034082E0LogY * q11EdgeS003G034082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G034082E0LogY) * q11EdgeS003G034082E0LogP6) / ((1 : Rat) - (q11EdgeS003G034082E0LogY ^ 2))))) + ((q11EdgeS003G034082E0LogUp - q11EdgeS003G034082E0LogDown) / q11EdgeS003G034082E0LogDown)) + ((q11EdgeS003G034082E0LogK : Rat) * L2.hi))) = q11EdgeS003G034082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G034082E0LogValue : QI := ⟨((1870703421971 : Rat) / 1099511627776), ((1870703423511 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G034082E0LogValue_exact : logI q11EdgeS003G034082E0LogArgument = q11EdgeS003G034082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G034082E0LogArgument q11EdgeS003G034082E0LogK q11EdgeS003G034082E0LogPositive q11EdgeS003G034082E0LogValue q11EdgeS003G034082E0LogK_exact q11EdgeS003G034082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E0LogArgument = N3.frac (9374415356330853362669822090690711841808241) (1710164143745326980421736428247106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1710164143745326980421736428247106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710164143745326980421736428247106024999999 rfl
  have hInt7 : (0 : Int) * 1710164143745326980421736428247106025000000 < (9374415356330853362669822090690711841808241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9374415356330853362669822090690711841808240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G034082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082E0LogPositive.lo = N3.frac (1870703421971) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G034082E0LogPositive.hi = N3.frac (1870703423511) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G034082E0LogValue.lo = N3.frac (1870703421971) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G034082E0LogValue.hi = N3.frac (1870703423511) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1870703421971 : Int) * 1099511627776 = (1870703421971 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G034082E0LogPositive.lo = q11EdgeS003G034082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1870703423511 : Int) * 1099511627776 = (1870703423511 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G034082E0LogPositive.hi = q11EdgeS003G034082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G034082E0AtanMagnitude : Rat := ((2999328586988433650329 : Rat) / 615177522025000000000)
def q11EdgeS003G034082E0AtanReduced : Rat := ((615177522025000000000 : Rat) / 2999328586988433650329)
def q11EdgeS003G034082E0AtanRatio : Rat := ((-538618498888433650329 : Rat) / 12612491869978734601316)
def q11EdgeS003G034082E0AtanDown : Rat := ((-46954821345 : Rat) / 1099511627776)
def q11EdgeS003G034082E0AtanUp : Rat := ((-1467338167 : Rat) / 34359738368)
def q11EdgeS003G034082E0AtanIndex : Nat := 1
theorem q11EdgeS003G034082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G034082E0AtanArgument = q11EdgeS003G034082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G034082E0AtanArgument = N3.frac (2999328586988433650329) (615177522025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (0 : Int) * 615177522025000000000 ≤ (2999328586988433650329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999328586988433650329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G034082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G034082E0AtanMagnitude = N3.frac (2999328586988433650329) (615177522025000000000) := rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2999328586988433650329 : Int) * 615177522025000000000 = (2999328586988433650329 : Int) * 615177522025000000000 := rfl
  have hBridge11 : q11EdgeS003G034082E0AtanArgument = q11EdgeS003G034082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G034082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G034082E0AtanMagnitude = q11EdgeS003G034082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G034082E0AtanMagnitude = N3.frac (2999328586988433650329) (615177522025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt5 : (1 : Int) * 615177522025000000000 < (2999328586988433650329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384151064963433650328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (615177522025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 615177522025000000000 * (2999328586988433650329 : Int) = (615177522025000000000 : Int) * 1 * (2999328586988433650329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G034082E0AtanMagnitude) = N3.frac (615177522025000000000) (2999328586988433650329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G034082E0AtanReduced = N3.frac (615177522025000000000) (2999328586988433650329) := rfl
  have hInt14 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615177522025000000000 : Int) * 2999328586988433650329 = (615177522025000000000 : Int) * 2999328586988433650329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G034082E0AtanMagnitude) = q11EdgeS003G034082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G034082E0AtanIndex_exact : atIdx q11EdgeS003G034082E0AtanReduced = q11EdgeS003G034082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G034082E0AtanReduced = N3.frac (615177522025000000000) (2999328586988433650329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2999328586988433650329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2999328586988433650328 rfl
  have hInt12 : (1 : Int) * 2999328586988433650329 ≤ (615177522025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1922091589211566349671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G034082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2999328586988433650329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2999328586988433650328 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (615177522025000000000 : Int) * 8 < (3 : Int) * 2999328586988433650329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076565584765300950986 rfl
  have hBridge25 : q11EdgeS003G034082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G034082E0AtanIndex]
theorem q11EdgeS003G034082E0AtanRatio_exact : (q11EdgeS003G034082E0AtanReduced - (q11EdgeS003G034082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G034082E0AtanReduced * ((q11EdgeS003G034082E0AtanIndex : Rat) / 4)) = q11EdgeS003G034082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G034082E0AtanReduced = N3.frac (615177522025000000000) (2999328586988433650329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G034082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G034082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G034082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11997314347953734601316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((615177522025000000000 : Int) * 4 - (1 : Int) * 2999328586988433650329) * (11997314347953734601316 : Int) = (-538618498888433650329 : Int) * 2999328586988433650329 * 4 := rfl
  have hBridge16 : (q11EdgeS003G034082E0AtanReduced - ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-538618498888433650329) (11997314347953734601316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615177522025000000000 : Int) * (1 : Int) * (2999328586988433650329 : Int) = (153794380506250000000 : Int) * 2999328586988433650329 * 4 := rfl
  have hBridge22 : (q11EdgeS003G034082E0AtanReduced * ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (153794380506250000000) (2999328586988433650329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2999328586988433650329 + (153794380506250000000 : Int) * 1) * (2999328586988433650329 : Int) = (3153122967494683650329 : Int) * 1 * 2999328586988433650329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G034082E0AtanReduced * ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3153122967494683650329) (2999328586988433650329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11997314347953734601316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2999328586988433650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12612491869978734601316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3153122967494683650329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-538618498888433650329 : Int) * 2999328586988433650329 * (12612491869978734601316 : Int) = (-538618498888433650329 : Int) * 11997314347953734601316 * (3153122967494683650329 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G034082E0AtanReduced - ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082E0AtanReduced * ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-538618498888433650329) (12612491869978734601316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G034082E0AtanRatio = N3.frac (-538618498888433650329) (12612491869978734601316) := rfl
  have hInt35 : (12612491869978734601316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12612491869978734601316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-538618498888433650329 : Int) * 12612491869978734601316 = (-538618498888433650329 : Int) * 12612491869978734601316 := rfl
  have hBridge38 : ((q11EdgeS003G034082E0AtanReduced - ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G034082E0AtanReduced * ((q11EdgeS003G034082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G034082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G034082E0AtanDown_exact : rdn q11EdgeS003G034082E0AtanRatio = q11EdgeS003G034082E0AtanDown := by
  have hBridge1 : q11EdgeS003G034082E0AtanRatio = N3.frac (-538618498888433650329) (12612491869978734601316) := rfl
  have hInt2 : 0 < (12612491869978734601316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46954821345 : Int) * 12612491869978734601316 ≤ (-538618498888433650329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7029122661750193951716 rfl
  have hInt4 : (-538618498888433650329 : Int) * 1099511627776 < ((-46954821345 : Int)+1) * 12612491869978734601316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5583369208228540649599 rfl
  have hBridge5 : (rdn q11EdgeS003G034082E0AtanRatio) = N3.frac (-46954821345) 1099511627776 := root129_rdn_cert (-46954821345 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46954821345 : Int) * 1099511627776 = (-46954821345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G034082E0AtanRatio) = q11EdgeS003G034082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G034082E0AtanUp_exact : rup q11EdgeS003G034082E0AtanRatio = q11EdgeS003G034082E0AtanUp := by
  have hBridge1 : q11EdgeS003G034082E0AtanRatio = N3.frac (-538618498888433650329) (12612491869978734601316) := rfl
  have hInt2 : 0 < (12612491869978734601316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46954821344 : Int)-1) * 12612491869978734601316 < (-538618498888433650329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029122661750193951715 rfl
  have hInt4 : (-538618498888433650329 : Int) * 1099511627776 ≤ (-46954821344 : Int) * 12612491869978734601316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5583369208228540649600 rfl
  have hBridge5 : (rup q11EdgeS003G034082E0AtanRatio) = N3.frac (-46954821344) 1099511627776 := root129_rup_cert (-46954821344 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G034082E0AtanUp = N3.frac (-1467338167) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46954821344 : Int) * 34359738368 = (-1467338167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G034082E0AtanRatio) = q11EdgeS003G034082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G034082E0AtanH0 : Rat := ((198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G034082E0AtanH1 : Rat := ((164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G034082E0AtanH2 : Rat := ((135870251060188036429588088856185676451011708360861989940926949601836238877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G034082E0AtanH3 : Rat := ((16053748183155332919115206218475160401785798731911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G034082E0AtanH4 : Rat := ((13278341218533053113286711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G034082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G034082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G034082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G034082E0AtanP1 : Rat := ((2204755247540867609025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G034082E0AtanP2 : Rat := ((4860945701558992407152964378842420261450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G034082E0AtanP3 : Rat := ((10717195543523412668906221984101875008637871444234389921841890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G034082E0AtanP4 : Rat := ((23628793113504844878196160204735061754319590087528605828133206358575039381429312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G034082E0AtanP5 : Rat := ((52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G034082E0AtanP6 : Rat := ((114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G034082E0AtanH6_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 6 0 = q11EdgeS003G034082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G034082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G034082E0AtanH5_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 5 1 = q11EdgeS003G034082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2204755247540867609025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH6)) = q11EdgeS003G034082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E0AtanDown ^ 2) 5 0 q11EdgeS003G034082E0AtanH6 q11EdgeS003G034082E0AtanH5 q11EdgeS003G034082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e26a8e35ce987c0 : q11EdgeS003G034082E0AtanH4 = N3.frac (13278341218533053113286711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanH4_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 4 2 = q11EdgeS003G034082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH4 = N3.frac (13278341218533053113286711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e26a8e35ce987c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2204755247540867609025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2204755247540867609025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH5) = N3.frac (-2204755247540867609025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2204755247540867609025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278341218533053113286711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH5)) = N3.frac (13278341218533053113286711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278341218533053113286711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278341218533053113286711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH5)) = q11EdgeS003G034082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E0AtanDown ^ 2) 4 1 q11EdgeS003G034082E0AtanH5 q11EdgeS003G034082E0AtanH4 q11EdgeS003G034082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6829bd923da7151e : q11EdgeS003G034082E0AtanH3 = N3.frac (16053748183155332919115206218475160401785798731911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanH3_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 3 3 = q11EdgeS003G034082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH3 = N3.frac (16053748183155332919115206218475160401785798731911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6829bd923da7151e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E0AtanH4 = N3.frac (13278341218533053113286711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e26a8e35ce987c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2204755247540867609025 : Int) * (13278341218533053113286711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3252832497799883017903848771993259204208462975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH4) = N3.frac (-3252832497799883017903848771993259204208462975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3252832497799883017903848771993259204208462975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16053748183155332919115206218475160401785798731911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH4)) = N3.frac (16053748183155332919115206218475160401785798731911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16053748183155332919115206218475160401785798731911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16053748183155332919115206218475160401785798731911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH4)) = q11EdgeS003G034082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E0AtanDown ^ 2) 3 2 q11EdgeS003G034082E0AtanH4 q11EdgeS003G034082E0AtanH3 q11EdgeS003G034082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_436c4ea791ffd448 : q11EdgeS003G034082E0AtanH2 = N3.frac (135870251060188036429588088856185676451011708360861989940926949601836238877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanH2_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 2 4 = q11EdgeS003G034082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH2 = N3.frac (135870251060188036429588088856185676451011708360861989940926949601836238877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_436c4ea791ffd448
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E0AtanH3 = N3.frac (16053748183155332919115206218475160401785798731911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6829bd923da7151e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2204755247540867609025 : Int) * (16053748183155332919115206218475160401785798731911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-35394585549511389665163740203809853540910339712133966887345579539096775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH3) = N3.frac (-35394585549511389665163740203809853540910339712133966887345579539096775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-35394585549511389665163740203809853540910339712133966887345579539096775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135870251060188036429588088856185676451011708360861989940926949601836238877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH3)) = N3.frac (135870251060188036429588088856185676451011708360861989940926949601836238877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135870251060188036429588088856185676451011708360861989940926949601836238877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135870251060188036429588088856185676451011708360861989940926949601836238877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH3)) = q11EdgeS003G034082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E0AtanDown ^ 2) 2 3 q11EdgeS003G034082E0AtanH3 q11EdgeS003G034082E0AtanH2 q11EdgeS003G034082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_acc5dcb00a5d07f8 : q11EdgeS003G034082E0AtanH1 = N3.frac (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanH1_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 1 5 = q11EdgeS003G034082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH1 = N3.frac (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acc5dcb00a5d07f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E0AtanH2 = N3.frac (135870251060188036429588088856185676451011708360861989940926949601836238877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_436c4ea791ffd448
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2204755247540867609025 : Int) * (135870251060188036429588088856185676451011708360861989940926949601836238877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-59912129801928940790662371916991701189375359274111038401707987713141153744428595978000348212985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH2) = N3.frac (-59912129801928940790662371916991701189375359274111038401707987713141153744428595978000348212985) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-59912129801928940790662371916991701189375359274111038401707987713141153744428595978000348212985 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH2)) = N3.frac (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH2)) = q11EdgeS003G034082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E0AtanDown ^ 2) 1 4 q11EdgeS003G034082E0AtanH2 q11EdgeS003G034082E0AtanH1 q11EdgeS003G034082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_061ede3f36b80264 : q11EdgeS003G034082E0AtanH0 = N3.frac (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanH0_exact : hsum (-q11EdgeS003G034082E0AtanDown ^ 2) 0 6 = q11EdgeS003G034082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge8 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (-2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G034082E0AtanH0 = N3.frac (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_061ede3f36b80264
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G034082E0AtanH1 = N3.frac (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acc5dcb00a5d07f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2204755247540867609025 : Int) * (164291265376504289522044684259304537720840122143639930170717079839171495423876036563834079649477397 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-120740676487992362243205593758534885505157592990238247833573858056628325903656632986174199446291875763492102935390235975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH1) = N3.frac (-120740676487992362243205593758534885505157592990238247833573858056628325903656632986174199446291875763492102935390235975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-120740676487992362243205593758534885505157592990238247833573858056628325903656632986174199446291875763492102935390235975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH1)) = N3.frac (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G034082E0AtanDown ^ 2)) * q11EdgeS003G034082E0AtanH1)) = q11EdgeS003G034082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G034082E0AtanDown ^ 2) 0 5 q11EdgeS003G034082E0AtanH1 q11EdgeS003G034082E0AtanH0 q11EdgeS003G034082E0AtanH1_exact hBridge33
theorem q11EdgeS003G034082E0AtanP0_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G034082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G034082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc2630f85185dd3d : q11EdgeS003G034082E0AtanP1 = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanP1_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G034082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP1 = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc2630f85185dd3d
  have hBridge2 : q11EdgeS003G034082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge10 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2204755247540867609025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0AtanP0 * (q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2204755247540867609025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2204755247540867609025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E0AtanP0 * (q11EdgeS003G034082E0AtanDown ^ 2)) = q11EdgeS003G034082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0AtanDown ^ 2) 0 q11EdgeS003G034082E0AtanP0 q11EdgeS003G034082E0AtanP1 q11EdgeS003G034082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cdc129ed4ac5246c : q11EdgeS003G034082E0AtanP2 = N3.frac (4860945701558992407152964378842420261450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanP2_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G034082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP2 = N3.frac (4860945701558992407152964378842420261450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdc129ed4ac5246c
  have hBridge2 : q11EdgeS003G034082E0AtanP1 = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc2630f85185dd3d
  have hBridge3 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge10 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2204755247540867609025 : Int) * (2204755247540867609025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4860945701558992407152964378842420261450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0AtanP1 * (q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (4860945701558992407152964378842420261450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4860945701558992407152964378842420261450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4860945701558992407152964378842420261450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E0AtanP1 * (q11EdgeS003G034082E0AtanDown ^ 2)) = q11EdgeS003G034082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0AtanDown ^ 2) 1 q11EdgeS003G034082E0AtanP1 q11EdgeS003G034082E0AtanP2 q11EdgeS003G034082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34590b3ce50e2445 : q11EdgeS003G034082E0AtanP3 = N3.frac (10717195543523412668906221984101875008637871444234389921841890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanP3_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G034082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP3 = N3.frac (10717195543523412668906221984101875008637871444234389921841890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34590b3ce50e2445
  have hBridge2 : q11EdgeS003G034082E0AtanP2 = N3.frac (4860945701558992407152964378842420261450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cdc129ed4ac5246c
  have hBridge3 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge10 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4860945701558992407152964378842420261450625 : Int) * (2204755247540867609025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10717195543523412668906221984101875008637871444234389921841890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0AtanP2 * (q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (10717195543523412668906221984101875008637871444234389921841890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10717195543523412668906221984101875008637871444234389921841890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10717195543523412668906221984101875008637871444234389921841890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E0AtanP2 * (q11EdgeS003G034082E0AtanDown ^ 2)) = q11EdgeS003G034082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0AtanDown ^ 2) 2 q11EdgeS003G034082E0AtanP2 q11EdgeS003G034082E0AtanP3 q11EdgeS003G034082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9afd34100463c98 : q11EdgeS003G034082E0AtanP4 = N3.frac (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanP4_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G034082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP4 = N3.frac (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9afd34100463c98
  have hBridge2 : q11EdgeS003G034082E0AtanP3 = N3.frac (10717195543523412668906221984101875008637871444234389921841890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34590b3ce50e2445
  have hBridge3 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge10 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10717195543523412668906221984101875008637871444234389921841890625 : Int) * (2204755247540867609025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0AtanP3 * (q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E0AtanP3 * (q11EdgeS003G034082E0AtanDown ^ 2)) = q11EdgeS003G034082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0AtanDown ^ 2) 3 q11EdgeS003G034082E0AtanP3 q11EdgeS003G034082E0AtanP4 q11EdgeS003G034082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d995b3c4782e6653 : q11EdgeS003G034082E0AtanP5 = N3.frac (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanP5_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G034082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP5 = N3.frac (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d995b3c4782e6653
  have hBridge2 : q11EdgeS003G034082E0AtanP4 = N3.frac (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9afd34100463c98
  have hBridge3 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge10 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23628793113504844878196160204735061754319590087528605828133206358575039381429312890625 : Int) * (2204755247540867609025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0AtanP4 * (q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E0AtanP4 * (q11EdgeS003G034082E0AtanDown ^ 2)) = q11EdgeS003G034082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0AtanDown ^ 2) 4 q11EdgeS003G034082E0AtanP4 q11EdgeS003G034082E0AtanP5 q11EdgeS003G034082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d84ef8b18e09cc97 : q11EdgeS003G034082E0AtanP6 = N3.frac (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanP6_exact : (q11EdgeS003G034082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G034082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G034082E0AtanP6 = N3.frac (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d84ef8b18e09cc97
  have hBridge2 : q11EdgeS003G034082E0AtanP5 = N3.frac (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d995b3c4782e6653
  have hBridge3 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46954821345 : Int) * (-46954821345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2204755247540867609025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G034082E0AtanDown ^ 2) = (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanDown) := pow_two q11EdgeS003G034082E0AtanDown
  have hBridge10 : (q11EdgeS003G034082E0AtanDown ^ 2) = N3.frac (2204755247540867609025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52095705610057322140571810993665696172576048495012441618531154439556168921807320311489093309575955087890625 : Int) * (2204755247540867609025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G034082E0AtanP5 * (q11EdgeS003G034082E0AtanDown ^ 2)) = N3.frac (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G034082E0AtanP5 * (q11EdgeS003G034082E0AtanDown ^ 2)) = q11EdgeS003G034082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G034082E0AtanDown ^ 2) 5 q11EdgeS003G034082E0AtanP5 q11EdgeS003G034082E0AtanP6 q11EdgeS003G034082E0AtanP5_exact hBridge19
def q11EdgeS003G034082E0AtanSeries : QI := ⟨((-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845 : Rat) / (1001 * 2 ^ 520)), ((-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G034082E0AtanShifted : QI := ⟨((331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711 : Rat) / (477313995361328125 * 2 ^ 520)), ((331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G034082E0AtanPositive : QI := ⟨((2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G034082E0AtanValue : QI := ⟨((1504678245733 : Rat) / 1099511627776), ((1504678245735 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_26ee1c11e09dcf71 : q11EdgeS003G034082E0AtanSeries.lo = N3.frac (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a30fa77dd316c41 : q11EdgeS003G034082E0AtanSeries.hi = N3.frac (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanSeries_exact : atser q11EdgeS003G034082E0AtanRatio = q11EdgeS003G034082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G034082E0AtanRatio q11EdgeS003G034082E0AtanDown q11EdgeS003G034082E0AtanUp q11EdgeS003G034082E0AtanH0 q11EdgeS003G034082E0AtanP6 q11EdgeS003G034082E0AtanSeries
    q11EdgeS003G034082E0AtanDown_exact q11EdgeS003G034082E0AtanUp_exact q11EdgeS003G034082E0AtanH0_exact q11EdgeS003G034082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E0AtanDown = N3.frac (-46954821345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G034082E0AtanUp = N3.frac (-1467338167) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G034082E0AtanH0 = N3.frac (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_061ede3f36b80264
  have hBridge7 : q11EdgeS003G034082E0AtanP6 = N3.frac (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d84ef8b18e09cc97
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46954821345 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46954821344 rfl
  have hBridge11 : q11EdgeS003G034082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-46954821345 : Int) * (198712499936203969041262570650473379437882188454859972240127196595573238569393115353496518003124321144801052138966166753977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-9330509933522781263812394938128417971184154684055571593526831956220833634888917116496405523916278651178539278753186472932468603239065 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanH0) = N3.frac (-9330509933522781263812394938128417971184154684055571593526831956220833634888917116496405523916278651178539278753186472932468603239065) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G034082E0AtanDown) = N3.frac (46954821345) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46954821345) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46954821345 : Int) * (114858280318118096693976954687941997758853034934928435113217564119421154415768781146692190376177606460778672595877561074462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) = N3.frac (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) / (13 : Rat)) = N3.frac (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-9330509933522781263812394938128417971184154684055571593526831956220833634888917116496405523916278651178539278753186472932468603239065 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanH0) - (((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) / (13 : Rat))) = N3.frac (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-9330509933522781263812394938128417971184154684055571593526831956220833634888917116496405523916278651178539278753186472932468603239065 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5393150032331164996877123044919476730489334647480608371101555571343502550406080969571336036820147855355580321325678263745731271129150390625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-146638626794484077273762251313844807195296341225364481744536748857272061605500875182188414166201236320818775408325785771681870220846686593819896643017799472595 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanH0) + (((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) / (13 : Rat))) = N3.frac (-146638626794484077273762251313844807195296341225364481744536748857272061605500875182188414166201236320818775408325785771681870220846686593819896643017799472595) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1467338167 : Int) * 1099511627776 - (-46954821345 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G034082E0AtanUp - q11EdgeS003G034082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-146638626794484077273762251313844807195296341225364481744536748857272061605500875182188414166201236320818775408325785771681870220846686593819896643017799472595 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanH0) + (((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G034082E0AtanUp - q11EdgeS003G034082E0AtanDown)) = N3.frac (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G034082E0AtanSeries.lo = N3.frac (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26ee1c11e09dcf71
  have hBridge53 : q11EdgeS003G034082E0AtanSeries.hi = N3.frac (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a30fa77dd316c41
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanH0) - (((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) / (13 : Rat))) = q11EdgeS003G034082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G034082E0AtanDown * q11EdgeS003G034082E0AtanH0) + (((-q11EdgeS003G034082E0AtanDown) * q11EdgeS003G034082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G034082E0AtanUp - q11EdgeS003G034082E0AtanDown)) = q11EdgeS003G034082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_933f1e0617a00269 : q11EdgeS003G034082E0AtanShifted.lo = N3.frac (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65a2bee391e004c5 : q11EdgeS003G034082E0AtanShifted.hi = N3.frac (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanShifted_exact : atanS q11EdgeS003G034082E0AtanReduced = q11EdgeS003G034082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G034082E0AtanReduced q11EdgeS003G034082E0AtanRatio q11EdgeS003G034082E0AtanIndex q11EdgeS003G034082E0AtanSeries q11EdgeS003G034082E0AtanShifted
    q11EdgeS003G034082E0AtanIndex_exact q11EdgeS003G034082E0AtanRatio_exact q11EdgeS003G034082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G034082E0AtanSeries.lo = N3.frac (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26ee1c11e09dcf71
  have hBridge9 : q11EdgeS003G034082E0AtanSeries.hi = N3.frac (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a30fa77dd316c41
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-146638626794484078104307356292844216714373290142963898239894284569285750755140433169087806928737705634804525078628555496441239705001139210662512396906959628845 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G034082E0AtanSeries.lo) = N3.frac (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-146638626791359206974895943090231828368273381753310135003729112735262045488915878071629828780460809911652219945194799013629342191328343170164929069426203006419 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G034082E0AtanSeries.hi) = N3.frac (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G034082E0AtanShifted.lo = N3.frac (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_933f1e0617a00269
  have hBridge21 : q11EdgeS003G034082E0AtanShifted.hi = N3.frac (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65a2bee391e004c5
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G034082E0AtanSeries.lo) = q11EdgeS003G034082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G034082E0AtanSeries.hi) = q11EdgeS003G034082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G034082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9fbcafb1ac364ac7 : q11EdgeS003G034082E0AtanPositive.lo = N3.frac (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73167078f225353a : q11EdgeS003G034082E0AtanPositive.hi = N3.frac (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G034082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G034082E0AtanPositive_exact : atanP q11EdgeS003G034082E0AtanMagnitude = q11EdgeS003G034082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G034082E0AtanMagnitude q11EdgeS003G034082E0AtanReduced q11EdgeS003G034082E0AtanShifted q11EdgeS003G034082E0AtanPositive
    q11EdgeS003G034082E0AtanReduced_exact q11EdgeS003G034082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E0AtanMagnitude = N3.frac (2999328586988433650329) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (1 : Int) * 615177522025000000000 < (2999328586988433650329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384151064963433650328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G034082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G034082E0AtanShifted.lo = N3.frac (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_933f1e0617a00269
  have hBridge24 : q11EdgeS003G034082E0AtanShifted.hi = N3.frac (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65a2bee391e004c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (331433636852721865189430371734149317693891964963713268038933934134025040656585591653335487332400379906985377952237744667846842274341453604517954136750603658796545016061080337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082E0AtanShifted.hi) = N3.frac (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (331433636851231810517054179803186216940681519993804440330378771432672370949750601619183119323377691312488180165078839403781971858951597085108420427477993479428341565705833711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082E0AtanShifted.lo) = N3.frac (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G034082E0AtanPositive.lo = N3.frac (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fbcafb1ac364ac7
  have hBridge46 : q11EdgeS003G034082E0AtanPositive.hi = N3.frac (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73167078f225353a
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G034082E0AtanShifted.hi) = q11EdgeS003G034082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G034082E0AtanShifted.lo) = q11EdgeS003G034082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G034082E0AtanValue_exact : atanI q11EdgeS003G034082E0AtanArgument = q11EdgeS003G034082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G034082E0AtanArgument q11EdgeS003G034082E0AtanMagnitude q11EdgeS003G034082E0AtanPositive q11EdgeS003G034082E0AtanValue
    q11EdgeS003G034082E0AtanMagnitude_exact q11EdgeS003G034082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E0AtanArgument = N3.frac (2999328586988433650329) (615177522025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (615177522025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615177522024999999999 rfl
  have hInt7 : (0 : Int) * 615177522025000000000 ≤ (2999328586988433650329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999328586988433650329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G034082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G034082E0AtanPositive.lo = N3.frac (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fbcafb1ac364ac7
  have hBridge10 : q11EdgeS003G034082E0AtanPositive.hi = N3.frac (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73167078f225353a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1504678245733 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 928868409513597858954043324764896844437672088963545242111343308652317994979453174493814534212585760451660000169350519784071614249107186832364868966999428630328577462766665728 rfl
  have hInt13 : (2242052249642888904807566142473117177520489458806500793948597435496265754252825703080954062412031548035978713825301488044400848332295445885160242749762167912701779398621809903 : Int) * 1099511627776 < ((1504678245733 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 709463589738421146987558118497316531246757255081008685025044021079796970121086440225262146996529270202358785236493295756041622652108452390826059091483259369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G034082E0AtanPositive.lo) = N3.frac (1504678245733) 1099511627776 := root129_rdn_cert (1504678245733 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1504678245735 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 928868857567985441529356564444089567890304918521544008668188304793340291731420378284581160833753718607343828043789156216073632679616643307744292135352494979257458715938258943 rfl
  have hInt17 : (2242052249644378959488133994400340373303407910992720688535574744917841193595342629763767005246556934704071295018505968461735812674714521482270342643540856288185937489269469969 : Int) * 1099511627776 ≤ (1504678245735 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 709463141684033564412244878818123807794124425523009918468199024938774673369119236434495520375361312046674957362054659324039604221598995915446635923130193020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G034082E0AtanPositive.hi) = N3.frac (1504678245735) 1099511627776 := root129_rup_cert (1504678245735 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G034082E0AtanValue.lo = N3.frac (1504678245733) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G034082E0AtanValue.hi = N3.frac (1504678245735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1504678245733 : Int) * 1099511627776 = (1504678245733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G034082E0AtanPositive.lo) = q11EdgeS003G034082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1504678245735 : Int) * 1099511627776 = (1504678245735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G034082E0AtanPositive.hi) = q11EdgeS003G034082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G034082E0 : EV := ⟨⟨((331317545531 : Rat) / 1099511627776), ((331317547299 : Rat) / 1099511627776)⟩, ⟨((1870703421971 : Rat) / 2199023255552), ((1870703423511 : Rat) / 2199023255552)⟩, ⟨((1504678245733 : Rat) / 1099511627776), ((1504678245735 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G034082E0AtU_exact : edge q11EdgeS003G034082E0U q11EdgeS003G034082Y = q11EdgeS003G034082E0 := by
  refine q11Edge082_exact q11EdgeS003G034082E0U q11EdgeS003G034082Y q11EdgeS003G034082E0LogArgument q11EdgeS003G034082E0AtanArgument q11EdgeS003G034082E0LogValue q11EdgeS003G034082E0AtanValue q11EdgeS003G034082E0
    q11EdgeS003G034082E0LogArgument_exact q11EdgeS003G034082E0AtanArgument_exact q11EdgeS003G034082E0LogValue_exact q11EdgeS003G034082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G034082E0U = N3.frac (2999328586988433650329) (1307732443485794605000) := rfl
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
  have hInt18 : (0 : Int) * 1307732443485794605000 ≤ (2999328586988433650329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2999328586988433650329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G034082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (261546488697158921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261546488697158920 rfl
  have hInt22 : (0 : Int) * 261546488697158921 ≤ (123035504405000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123035504405000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G034082E0LogValue.lo = N3.frac (1870703421971) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G034082E0LogValue.hi = N3.frac (1870703423511) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1870703421971 : Int) * (2199023255552 : Int) = (1870703421971 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) = N3.frac (1870703421971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1870703423511 : Int) * (2199023255552 : Int) = (1870703423511 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) = N3.frac (1870703423511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G034082E0AtanValue.lo = N3.frac (1504678245733) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G034082E0AtanValue.hi = N3.frac (1504678245735) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1870703421971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-328319833581 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) - (1 : Rat)) = N3.frac (-328319833581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2999328586988433650329 : Int) * (-328319833581 : Int) * (2875734055265103907352697896960000 : Int) = (-984739062534778418047877625898149 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) - (1 : Rat))) = N3.frac (-984739062534778418047877625898149) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (123035504405000000 : Int) * (1504678245733 : Int) * (4493334461351724855238590464 : Int) = (2892638233296721780529140625 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.lo) = N3.frac (2892638233296721780529140625) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-984739062534778418047877625898149 : Int) * 4493334461351724855238590464 + (2892638233296721780529140625 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (866549406775123521490772374101851 : Int) * 2875734055265103907352697896960000 * 4493334461351724855238590464 := rfl
  have hBridge57 : ((q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.lo)) = N3.frac (866549406775123521490772374101851) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1870703423511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-328319832041 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) - (1 : Rat)) = N3.frac (-328319832041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1307732443485794605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2999328586988433650329 : Int) * (-328319832041 : Int) * (2875734055265103907352697896960000 : Int) = (-984739057915812394085689804391489 : Int) * 1307732443485794605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) - (1 : Rat))) = N3.frac (-984739057915812394085689804391489) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (261546488697158921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (123035504405000000 : Int) * (1504678245735 : Int) * (4493334461351724855238590464 : Int) = (2892638233300566640041796875 : Int) * 261546488697158921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.hi) = N3.frac (2892638233300566640041796875) (4493334461351724855238590464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4493334461351724855238590464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2875734055265103907352697896960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-984739057915812394085689804391489 : Int) * 4493334461351724855238590464 + (2892638233300566640041796875 : Int) * 2875734055265103907352697896960000) * (2875734055265103907352697896960000 : Int) = (866549411396550255541060195608511 : Int) * 2875734055265103907352697896960000 * 4493334461351724855238590464 := rfl
  have hBridge77 : ((q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.hi)) = N3.frac (866549411396550255541060195608511) (2875734055265103907352697896960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (331317545531 : Int) * 2875734055265103907352697896960000 ≤ (866549406775123521490772374101851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1299891798010960060485472538853376 rfl
  have hInt80 : (866549406775123521490772374101851 : Int) * 1099511627776 < ((331317545531 : Int)+1) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575842257254143846867225358106623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.lo))) = N3.frac (331317545531) 1099511627776 := root129_rdn_cert (331317545531 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2875734055265103907352697896960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((331317547299 : Int)-1) * 2875734055265103907352697896960000 < (866549411396550255541060195608511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190247147727763834364966035521535 rfl
  have hInt84 : (866549411396550255541060195608511 : Int) * 1099511627776 ≤ (331317547299 : Int) * 2875734055265103907352697896960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685486907537340072987731861438464 rfl
  have hBridge85 : (rup ((q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.hi))) = N3.frac (331317547299) 1099511627776 := root129_rup_cert (331317547299 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G034082E0.g.lo = N3.frac (331317545531) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (331317545531 : Int) * 1099511627776 = (331317545531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.lo))) = q11EdgeS003G034082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G034082E0.g.hi = N3.frac (331317547299) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (331317547299 : Int) * 1099511627776 = (331317547299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G034082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G034082Y * q11EdgeS003G034082E0AtanValue.hi))) = q11EdgeS003G034082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G034082E0.l.lo = N3.frac (1870703421971) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1870703421971 : Int) * 2199023255552 = (1870703421971 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.lo) = q11EdgeS003G034082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G034082E0.l.hi = N3.frac (1870703423511) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1870703423511 : Int) * 2199023255552 = (1870703423511 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G034082E0LogValue.hi) = q11EdgeS003G034082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G034082E0.a.lo = N3.frac (1504678245733) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1504678245733 : Int) * 1099511627776 = (1504678245733 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G034082E0AtanValue.lo = q11EdgeS003G034082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G034082E0.a.hi = N3.frac (1504678245735) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1504678245735 : Int) * 1099511627776 = (1504678245735 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G034082E0AtanValue.hi = q11EdgeS003G034082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G034082E0_exact : edge (q11EdgeS003G034082X) q11EdgeS003G034082Y = q11EdgeS003G034082E0 := by
  rw [q11EdgeS003G034082E0U_exact]
  exact q11EdgeS003G034082E0AtU_exact

end Li2Lean.P0.Q11Data
end
