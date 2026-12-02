/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G004.Coordinates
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
def q11EdgeS002G004082P04U : Rat := ((330521632678978379011 : Rat) / 200842443147102445000)
def q11EdgeS002G004082P04LogArgument : Rat := ((110128120890321494672772171068405165338121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082P04AtanArgument : Rat := ((330521632678978379011 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082P04U_exact : q11EdgeS002G004082X - pinnedEdge 4 = q11EdgeS002G004082P04U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (24 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (330521632678978379011 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 4) = N3.frac (330521632678978379011) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P04U = N3.frac (330521632678978379011) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330521632678978379011 : Int) * 200842443147102445000 = (330521632678978379011 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 4) = q11EdgeS002G004082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P04LogArgument_exact : q11EdgeS002G004082P04U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P04LogArgument := by
  have hBridge1 : q11EdgeS002G004082P04U = N3.frac (330521632678978379011) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330521632678978379011 : Int) * (330521632678978379011 : Int) * (40337686969297077871785399324978025000000 : Int) = (109244549668777508307872171068405165338121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082P04U * q11EdgeS002G004082P04U) = N3.frac (109244549668777508307872171068405165338121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04U ^ 2) = (q11EdgeS002G004082P04U * q11EdgeS002G004082P04U) := pow_two q11EdgeS002G004082P04U
  have hBridge8 : (q11EdgeS002G004082P04U ^ 2) = N3.frac (109244549668777508307872171068405165338121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((109244549668777508307872171068405165338121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (110128120890321494672772171068405165338121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P04U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (110128120890321494672772171068405165338121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P04LogArgument = N3.frac (110128120890321494672772171068405165338121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110128120890321494672772171068405165338121 : Int) * 40337686969297077871785399324978025000000 = (110128120890321494672772171068405165338121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P04U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P04AtanArgument_exact : q11EdgeS002G004082P04U / q11EdgeS002G004082Y = q11EdgeS002G004082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P04U = N3.frac (330521632678978379011) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (330521632678978379011 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (330521632678978379011 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P04U / q11EdgeS002G004082Y) = N3.frac (330521632678978379011) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P04AtanArgument = N3.frac (330521632678978379011) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330521632678978379011 : Int) * 29724925930000000000 = (330521632678978379011 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P04U / q11EdgeS002G004082Y) = q11EdgeS002G004082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P04LogK : Int := 2
def q11EdgeS002G004082P04LogDown : Rat := ((750459177023 : Rat) / 1099511627776)
def q11EdgeS002G004082P04LogUp : Rat := ((11725924641 : Rat) / 17179869184)
def q11EdgeS002G004082P04LogY : Rat := ((-349052450753 : Rat) / 1849970804799)
theorem q11EdgeS002G004082P04LogK_exact : logRed q11EdgeS002G004082P04LogArgument = q11EdgeS002G004082P04LogK := by
  have hBridge1 : q11EdgeS002G004082P04LogArgument = N3.frac (110128120890321494672772171068405165338121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11761280993843643767038978405674324371719 : Int) * 110128120890321494672772171068405165338121 + (32110115190812197584620271962875007684061 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P04LogArgument.num = (110128120890321494672772171068405165338121 : Int) ∧ q11EdgeS002G004082P04LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (-11761280993843643767038978405674324371719) (32110115190812197584620271962875007684061) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 110128120890321494672772171068405165338121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110128120890321494672772171068405165338121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110128120890321494672772171068405165338121 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110128120890321494672772171068405165338121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (110128120890321494672772171068405165338121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P04LogArgument / pow2z (2 : Int)) = N3.frac (110128120890321494672772171068405165338121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161350747877188311487141597299912100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161350747877188311487141597299912099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (110128120890321494672772171068405165338121 : Int) * 3 ≤ (4 : Int) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315018628837788761930249875994432903985637 rfl
  have hBridge42 : (q11EdgeS002G004082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161350747877188311487141597299912100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161350747877188311487141597299912099999999 rfl
  have hInt45 : (2 : Int) * 161350747877188311487141597299912100000000 ≤ (110128120890321494672772171068405165338121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7682866916587861044033318605391296014363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110128120890321494672772171068405165338121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G004082P04LogDown_exact : rdn (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK) = q11EdgeS002G004082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogArgument = N3.frac (110128120890321494672772171068405165338121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110128120890321494672772171068405165338121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (110128120890321494672772171068405165338121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK) = N3.frac (110128120890321494672772171068405165338121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161350747877188311487141597299912100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750459177023 : Int) * 161350747877188311487141597299912100000000 ≤ (110128120890321494672772171068405165338121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69192457785781921453982908964155835248896 rfl
  have hInt18 : (110128120890321494672772171068405165338121 : Int) * 1099511627776 < ((750459177023 : Int)+1) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92158290091406390033158688335756264751103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK)) = N3.frac (750459177023) 1099511627776 := root129_rdn_cert (750459177023 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P04LogDown = N3.frac (750459177023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750459177023 : Int) * 1099511627776 = (750459177023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK)) = q11EdgeS002G004082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P04LogUp_exact : rup (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK) = q11EdgeS002G004082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogArgument = N3.frac (110128120890321494672772171068405165338121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110128120890321494672772171068405165338121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (110128120890321494672772171068405165338121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK) = N3.frac (110128120890321494672772171068405165338121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161350747877188311487141597299912100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750459177024 : Int)-1) * 161350747877188311487141597299912100000000 < (110128120890321494672772171068405165338121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69192457785781921453982908964155835248895 rfl
  have hInt18 : (110128120890321494672772171068405165338121 : Int) * 1099511627776 ≤ (750459177024 : Int) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92158290091406390033158688335756264751104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK)) = N3.frac (750459177024) 1099511627776 := root129_rup_cert (750459177024 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P04LogUp = N3.frac (11725924641) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750459177024 : Int) * 17179869184 = (11725924641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P04LogArgument / pow2z q11EdgeS002G004082P04LogK)) = q11EdgeS002G004082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P04LogY_exact : logCoordinate q11EdgeS002G004082P04LogDown = q11EdgeS002G004082P04LogY := by
  have hBridge1 : q11EdgeS002G004082P04LogDown = N3.frac (750459177023) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750459177023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349052450753 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P04LogDown - (1 : Rat)) = N3.frac (-349052450753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750459177023 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849970804799 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P04LogDown + (1 : Rat)) = N3.frac (1849970804799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349052450753 : Int) * 1099511627776 * (1849970804799 : Int) = (-349052450753 : Int) * 1099511627776 * (1849970804799 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P04LogDown - (1 : Rat)) / (q11EdgeS002G004082P04LogDown + (1 : Rat))) = N3.frac (-349052450753) (1849970804799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P04LogDown = ((q11EdgeS002G004082P04LogDown - (1 : Rat)) / (q11EdgeS002G004082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P04LogDown = N3.frac (-349052450753) (1849970804799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt23 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349052450753 : Int) * 1849970804799 = (-349052450753 : Int) * 1849970804799 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P04LogDown = q11EdgeS002G004082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P04LogH0 : Rat := ((60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884 : Rat) / 60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795)
def q11EdgeS002G004082P04LogH1 : Rat := ((5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121 : Rat) / 17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795)
def q11EdgeS002G004082P04LogH2 : Rat := ((1055773973626354424599903059539656709651516791928641400494977711861038717984 : Rat) / 5144328847696950807163900442801556849899826122308567634904700580844698970795)
def q11EdgeS002G004082P04LogH3 : Rat := ((44170602724750272288164425801402282820560271121085 : Rat) / 300627682617952357721182952402858962293188220200559)
def q11EdgeS002G004082P04LogH4 : Rat := ((1434920380929086547708796 : Rat) / 12548770588231752458578137)
def q11EdgeS002G004082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P04LogP1 : Rat := ((121837613376675490267009 : Rat) / 3422391978608659761430401)
def q11EdgeS002G004082P04LogP2 : Rat := ((14844404033324254361358643386925591890113806081 : Rat) / 11712766855244897054072063080630868660773567020801)
def q11EdgeS002G004082P04LogP3 : Rat := ((1808606759419322773366755864164529420781091362102184079313051937881729 : Rat) / 40085679332703512783095328125726417012206437316690137414841822707880771201)
def q11EdgeS002G004082P04LogP4 : Rat := ((220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561 : Rat) / 137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601)
def q11EdgeS002G004082P04LogP5 : Rat := ((26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049 : Rat) / 469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001)
def q11EdgeS002G004082P04LogP6 : Rat := ((3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441 : Rat) / 1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401)
theorem q11EdgeS002G004082P04LogH6_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 6 0 = q11EdgeS002G004082P04LogH6 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P04LogH5_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 5 1 = q11EdgeS002G004082P04LogH5 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121837613376675490267009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3422391978608659761430401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH6)) = q11EdgeS002G004082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 5 0 q11EdgeS002G004082P04LogH6 q11EdgeS002G004082P04LogH5 q11EdgeS002G004082P04LogH6_exact hBridge32
theorem q11EdgeS002G004082P04LogH4_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 4 2 = q11EdgeS002G004082P04LogH4 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH4 = N3.frac (1434920380929086547708796) (12548770588231752458578137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37646311764695257375734411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121837613376675490267009 : Int) * (1 : Int) * (37646311764695257375734411 : Int) = (121837613376675490267009 : Int) * 3422391978608659761430401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH5) = N3.frac (121837613376675490267009) (37646311764695257375734411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37646311764695257375734411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12548770588231752458578137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37646311764695257375734411 + (121837613376675490267009 : Int) * 9) * (12548770588231752458578137 : Int) = (1434920380929086547708796 : Int) * 9 * 37646311764695257375734411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH5)) = N3.frac (1434920380929086547708796) (12548770588231752458578137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12548770588231752458578137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12548770588231752458578137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1434920380929086547708796 : Int) * 12548770588231752458578137 = (1434920380929086547708796 : Int) * 12548770588231752458578137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH5)) = q11EdgeS002G004082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 4 1 q11EdgeS002G004082P04LogH5 q11EdgeS002G004082P04LogH4 q11EdgeS002G004082P04LogH5_exact hBridge32
theorem q11EdgeS002G004082P04LogH3_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 3 3 = q11EdgeS002G004082P04LogH3 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH3 = N3.frac (44170602724750272288164425801402282820560271121085) (300627682617952357721182952402858962293188220200559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P04LogH4 = N3.frac (1434920380929086547708796) (12548770588231752458578137) := rfl
  have hInt19 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12548770588231752458578137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42946811802564622531597564628979851756169745742937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121837613376675490267009 : Int) * (1434920380929086547708796 : Int) * (42946811802564622531597564628979851756169745742937 : Int) = (174827274597949965223837310346061580627217911164 : Int) * 3422391978608659761430401 * 12548770588231752458578137 := rfl
  have hBridge23 : ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH4) = N3.frac (174827274597949965223837310346061580627217911164) (42946811802564622531597564628979851756169745742937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42946811802564622531597564628979851756169745742937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300627682617952357721182952402858962293188220200559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42946811802564622531597564628979851756169745742937 + (174827274597949965223837310346061580627217911164 : Int) * 7) * (300627682617952357721182952402858962293188220200559 : Int) = (44170602724750272288164425801402282820560271121085 : Int) * 7 * 42946811802564622531597564628979851756169745742937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH4)) = N3.frac (44170602724750272288164425801402282820560271121085) (300627682617952357721182952402858962293188220200559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300627682617952357721182952402858962293188220200559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300627682617952357721182952402858962293188220200559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44170602724750272288164425801402282820560271121085 : Int) * 300627682617952357721182952402858962293188220200559 = (44170602724750272288164425801402282820560271121085 : Int) * 300627682617952357721182952402858962293188220200559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH4)) = q11EdgeS002G004082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 3 2 q11EdgeS002G004082P04LogH4 q11EdgeS002G004082P04LogH3 q11EdgeS002G004082P04LogH4_exact hBridge32
theorem q11EdgeS002G004082P04LogH2_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 2 4 = q11EdgeS002G004082P04LogH2 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH2 = N3.frac (1055773973626354424599903059539656709651516791928641400494977711861038717984) (5144328847696950807163900442801556849899826122308567634904700580844698970795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P04LogH3 = N3.frac (44170602724750272288164425801402282820560271121085) (300627682617952357721182952402858962293188220200559) := rfl
  have hInt19 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300627682617952357721182952402858962293188220200559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1028865769539390161432780088560311369979965224461713526980940116168939794159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121837613376675490267009 : Int) * (44170602724750272288164425801402282820560271121085 : Int) * (1028865769539390161432780088560311369979965224461713526980940116168939794159 : Int) = (5381640817392852633424594195869067934310313493385574702807519138419784765 : Int) * 3422391978608659761430401 * 300627682617952357721182952402858962293188220200559 := rfl
  have hBridge23 : ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH3) = N3.frac (5381640817392852633424594195869067934310313493385574702807519138419784765) (1028865769539390161432780088560311369979965224461713526980940116168939794159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1028865769539390161432780088560311369979965224461713526980940116168939794159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5144328847696950807163900442801556849899826122308567634904700580844698970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1028865769539390161432780088560311369979965224461713526980940116168939794159 + (5381640817392852633424594195869067934310313493385574702807519138419784765 : Int) * 5) * (5144328847696950807163900442801556849899826122308567634904700580844698970795 : Int) = (1055773973626354424599903059539656709651516791928641400494977711861038717984 : Int) * 5 * 1028865769539390161432780088560311369979965224461713526980940116168939794159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH3)) = N3.frac (1055773973626354424599903059539656709651516791928641400494977711861038717984) (5144328847696950807163900442801556849899826122308567634904700580844698970795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5144328847696950807163900442801556849899826122308567634904700580844698970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5144328847696950807163900442801556849899826122308567634904700580844698970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1055773973626354424599903059539656709651516791928641400494977711861038717984 : Int) * 5144328847696950807163900442801556849899826122308567634904700580844698970795 = (1055773973626354424599903059539656709651516791928641400494977711861038717984 : Int) * 5144328847696950807163900442801556849899826122308567634904700580844698970795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH3)) = q11EdgeS002G004082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 2 3 q11EdgeS002G004082P04LogH3 q11EdgeS002G004082P04LogH2 q11EdgeS002G004082P04LogH3_exact hBridge32
theorem q11EdgeS002G004082P04LogH1_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 1 5 = q11EdgeS002G004082P04LogH1 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH1 = N3.frac (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121) (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P04LogH2 = N3.frac (1055773973626354424599903059539656709651516791928641400494977711861038717984) (5144328847696950807163900442801556849899826122308567634904700580844698970795) := rfl
  have hInt19 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5144328847696950807163900442801556849899826122308567634904700580844698970795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121837613376675490267009 : Int) * (1055773973626354424599903059539656709651516791928641400494977711861038717984 : Int) * (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) = (128632981211844156112095951529544459805969749322400349799575994563157328958849807063899099210189856 : Int) * 3422391978608659761430401 * 5144328847696950807163900442801556849899826122308567634904700580844698970795 := rfl
  have hBridge23 : ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH2) = N3.frac (128632981211844156112095951529544459805969749322400349799575994563157328958849807063899099210189856) (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 + (128632981211844156112095951529544459805969749322400349799575994563157328958849807063899099210189856 : Int) * 3) * (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) = (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121 : Int) * 3 * 17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH2)) = N3.frac (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121) (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121 : Int) * 17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 = (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121 : Int) * 17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH2)) = q11EdgeS002G004082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 1 4 q11EdgeS002G004082P04LogH2 q11EdgeS002G004082P04LogH1 q11EdgeS002G004082P04LogH2_exact hBridge32
theorem q11EdgeS002G004082P04LogH0_exact : hsum (q11EdgeS002G004082P04LogY ^ 2) 0 6 = q11EdgeS002G004082P04LogH0 := by
  have hBridge1 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt2 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge6 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge8 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P04LogH0 = N3.frac (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884) (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P04LogH1 = N3.frac (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121) (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795) := rfl
  have hInt19 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121837613376675490267009 : Int) * (5997269575772902218331133806772693814707854649907021225022210884615156780098109130692955753118236121 : Int) * (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) = (730693011888717494081545210570301905299916770783242697870877282756794501825622669957620666449002364484345214497721398432089 : Int) * 3422391978608659761430401 * 17605909783683174186657113565729448064705654701753862625667904670155998353417777970887169961724138795 := rfl
  have hBridge23 : ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH1) = N3.frac (730693011888717494081545210570301905299916770783242697870877282756794501825622669957620666449002364484345214497721398432089) (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 + (730693011888717494081545210570301905299916770783242697870877282756794501825622669957620666449002364484345214497721398432089 : Int) * 1) * (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) = (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884 : Int) * 1 * 60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH1)) = N3.frac (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884) (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884 : Int) * 60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 = (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884 : Int) * 60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P04LogY ^ 2) * q11EdgeS002G004082P04LogH1)) = q11EdgeS002G004082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 0 5 q11EdgeS002G004082P04LogH1 q11EdgeS002G004082P04LogH0 q11EdgeS002G004082P04LogH1_exact hBridge32
theorem q11EdgeS002G004082P04LogP0_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P04LogP0 := by
  have hBridge1 : q11EdgeS002G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P04LogP1_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P04LogP1 := by
  have hBridge1 : q11EdgeS002G004082P04LogP1 = N3.frac (121837613376675490267009) (3422391978608659761430401) := rfl
  have hBridge2 : q11EdgeS002G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt4 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge8 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge10 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121837613376675490267009 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1 * 3422391978608659761430401 := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogP0 * (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121837613376675490267009 : Int) * 3422391978608659761430401 = (121837613376675490267009 : Int) * 3422391978608659761430401 := rfl
  have hBridge19 : (q11EdgeS002G004082P04LogP0 * (q11EdgeS002G004082P04LogY ^ 2)) = q11EdgeS002G004082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 0 q11EdgeS002G004082P04LogP0 q11EdgeS002G004082P04LogP1 q11EdgeS002G004082P04LogP0_exact hBridge19
theorem q11EdgeS002G004082P04LogP2_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P04LogP2 := by
  have hBridge1 : q11EdgeS002G004082P04LogP2 = N3.frac (14844404033324254361358643386925591890113806081) (11712766855244897054072063080630868660773567020801) := rfl
  have hBridge2 : q11EdgeS002G004082P04LogP1 = N3.frac (121837613376675490267009) (3422391978608659761430401) := rfl
  have hBridge3 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt4 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge8 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge10 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge9.trans hBridge8
  have hInt11 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11712766855244897054072063080630868660773567020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121837613376675490267009 : Int) * (121837613376675490267009 : Int) * (11712766855244897054072063080630868660773567020801 : Int) = (14844404033324254361358643386925591890113806081 : Int) * 3422391978608659761430401 * 3422391978608659761430401 := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogP1 * (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (14844404033324254361358643386925591890113806081) (11712766855244897054072063080630868660773567020801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11712766855244897054072063080630868660773567020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11712766855244897054072063080630868660773567020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14844404033324254361358643386925591890113806081 : Int) * 11712766855244897054072063080630868660773567020801 = (14844404033324254361358643386925591890113806081 : Int) * 11712766855244897054072063080630868660773567020801 := rfl
  have hBridge19 : (q11EdgeS002G004082P04LogP1 * (q11EdgeS002G004082P04LogY ^ 2)) = q11EdgeS002G004082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 1 q11EdgeS002G004082P04LogP1 q11EdgeS002G004082P04LogP2 q11EdgeS002G004082P04LogP1_exact hBridge19
theorem q11EdgeS002G004082P04LogP3_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P04LogP3 := by
  have hBridge1 : q11EdgeS002G004082P04LogP3 = N3.frac (1808606759419322773366755864164529420781091362102184079313051937881729) (40085679332703512783095328125726417012206437316690137414841822707880771201) := rfl
  have hBridge2 : q11EdgeS002G004082P04LogP2 = N3.frac (14844404033324254361358643386925591890113806081) (11712766855244897054072063080630868660773567020801) := rfl
  have hBridge3 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt4 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge8 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge10 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge9.trans hBridge8
  have hInt11 : (11712766855244897054072063080630868660773567020801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40085679332703512783095328125726417012206437316690137414841822707880771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14844404033324254361358643386925591890113806081 : Int) * (121837613376675490267009 : Int) * (40085679332703512783095328125726417012206437316690137414841822707880771201 : Int) = (1808606759419322773366755864164529420781091362102184079313051937881729 : Int) * 11712766855244897054072063080630868660773567020801 * 3422391978608659761430401 := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogP2 * (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (1808606759419322773366755864164529420781091362102184079313051937881729) (40085679332703512783095328125726417012206437316690137414841822707880771201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40085679332703512783095328125726417012206437316690137414841822707880771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40085679332703512783095328125726417012206437316690137414841822707880771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1808606759419322773366755864164529420781091362102184079313051937881729 : Int) * 40085679332703512783095328125726417012206437316690137414841822707880771201 = (1808606759419322773366755864164529420781091362102184079313051937881729 : Int) * 40085679332703512783095328125726417012206437316690137414841822707880771201 := rfl
  have hBridge19 : (q11EdgeS002G004082P04LogP2 * (q11EdgeS002G004082P04LogY ^ 2)) = q11EdgeS002G004082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 2 q11EdgeS002G004082P04LogP2 q11EdgeS002G004082P04LogP3 q11EdgeS002G004082P04LogP2_exact hBridge19
theorem q11EdgeS002G004082P04LogP4_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P04LogP4 := by
  have hBridge1 : q11EdgeS002G004082P04LogP4 = N3.frac (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561) (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601) := rfl
  have hBridge2 : q11EdgeS002G004082P04LogP3 = N3.frac (1808606759419322773366755864164529420781091362102184079313051937881729) (40085679332703512783095328125726417012206437316690137414841822707880771201) := rfl
  have hBridge3 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt4 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge8 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge10 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge9.trans hBridge8
  have hInt11 : (40085679332703512783095328125726417012206437316690137414841822707880771201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1808606759419322773366755864164529420781091362102184079313051937881729 : Int) * (121837613376675490267009 : Int) * (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 : Int) = (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561 : Int) * 40085679332703512783095328125726417012206437316690137414841822707880771201 * 3422391978608659761430401 := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogP3 * (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561) (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561 : Int) * 137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 = (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561 : Int) * 137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 := rfl
  have hBridge19 : (q11EdgeS002G004082P04LogP3 * (q11EdgeS002G004082P04LogY ^ 2)) = q11EdgeS002G004082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 3 q11EdgeS002G004082P04LogP3 q11EdgeS002G004082P04LogP4 q11EdgeS002G004082P04LogP3_exact hBridge19
theorem q11EdgeS002G004082P04LogP5_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P04LogP5 := by
  have hBridge1 : q11EdgeS002G004082P04LogP5 = N3.frac (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049) (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001) := rfl
  have hBridge2 : q11EdgeS002G004082P04LogP4 = N3.frac (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561) (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601) := rfl
  have hBridge3 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt4 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge8 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge10 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge9.trans hBridge8
  have hInt11 : (137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220356331104573390588045311395434173134672443820289377978050969505518908603225518004072578561 : Int) * (121837613376675490267009 : Int) * (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 : Int) = (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049 : Int) * 137188907405323435220704781031658036867836270403276851628581075351864922234424243928990934766681601 * 3422391978608659761430401 := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogP4 * (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049) (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049 : Int) * 469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 = (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049 : Int) * 469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 := rfl
  have hBridge19 : (q11EdgeS002G004082P04LogP4 * (q11EdgeS002G004082P04LogY ^ 2)) = q11EdgeS002G004082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 4 q11EdgeS002G004082P04LogP4 q11EdgeS002G004082P04LogP5 q11EdgeS002G004082P04LogP4_exact hBridge19
theorem q11EdgeS002G004082P04LogP6_exact : (q11EdgeS002G004082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P04LogP6 := by
  have hBridge1 : q11EdgeS002G004082P04LogP6 = N3.frac (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441) (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401) := rfl
  have hBridge2 : q11EdgeS002G004082P04LogP5 = N3.frac (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049) (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001) := rfl
  have hBridge3 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hInt4 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge8 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge10 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge9.trans hBridge8
  have hInt11 : (469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26847689474221704344818653828875791012958359570571720682121224460577418858589965133389013092553717754777585018994049 : Int) * (121837613376675490267009 : Int) * (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 : Int) = (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441 : Int) * 469514216258065086846964237254284795532423970660126585583495568553761415505269385755300037457256165280133419342271888752001 * 3422391978608659761430401 := rfl
  have hBridge15 : (q11EdgeS002G004082P04LogP5 * (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441) (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441 : Int) * 1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 = (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441 : Int) * 1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 := rfl
  have hBridge19 : (q11EdgeS002G004082P04LogP5 * (q11EdgeS002G004082P04LogY ^ 2)) = q11EdgeS002G004082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04LogY ^ 2) 5 q11EdgeS002G004082P04LogP5 q11EdgeS002G004082P04LogP6 q11EdgeS002G004082P04LogP5_exact hBridge19
def q11EdgeS002G004082P04LogPositive : QI := ⟨((552151776253 : Rat) / 549755813888), ((276075888565 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P04LogPositive_exact : logPos q11EdgeS002G004082P04LogArgument q11EdgeS002G004082P04LogK = q11EdgeS002G004082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P04LogArgument q11EdgeS002G004082P04LogK q11EdgeS002G004082P04LogDown q11EdgeS002G004082P04LogUp q11EdgeS002G004082P04LogY q11EdgeS002G004082P04LogH0 q11EdgeS002G004082P04LogP6 q11EdgeS002G004082P04LogPositive
    q11EdgeS002G004082P04LogDown_exact q11EdgeS002G004082P04LogUp_exact q11EdgeS002G004082P04LogY_exact q11EdgeS002G004082P04LogH0_exact q11EdgeS002G004082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04LogDown = N3.frac (750459177023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P04LogUp = N3.frac (11725924641) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G004082P04LogY = N3.frac (-349052450753) (1849970804799) := rfl
  have hBridge7 : q11EdgeS002G004082P04LogH0 = N3.frac (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884) (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795) := rfl
  have hBridge8 : q11EdgeS002G004082P04LogP6 = N3.frac (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441) (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750459177023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750459177022 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849970804799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849970804798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349052450753 : Int) * 1 < (0 : Int) * 1849970804799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349052450752 rfl
  have hBridge16 : q11EdgeS002G004082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082P04LogY) = N3.frac (349052450753) (1849970804799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349052450753) (1849970804799))
  have hInt18 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349052450753 : Int) * (60985017431673736972775288991536850665294326338832821181086141913822842825001860508554458806796876908768134030089280454938884 : Int) * (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) = (-21286969793740143617053121862453759600632363130635754106811125845425417015140421312295580767878034018871991977433441986190760243034779652 : Int) * 1849970804799 * 60254324419785019478693743780966548759994409568049578483215264631066048323176237838596838140347874544283788815591559056506795 := rfl
  have hBridge22 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0) = N3.frac (-21286969793740143617053121862453759600632363130635754106811125845425417015140421312295580767878034018871991977433441986190760243034779652) (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21286969793740143617053121862453759600632363130635754106811125845425417015140421312295580767878034018871991977433441986190760243034779652 : Int) * (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) = (-42573939587480287234106243724907519201264726261271508213622251690850834030280842624591161535756068037743983954866883972381520486069559304 : Int) * 1 * 111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) = N3.frac (-42573939587480287234106243724907519201264726261271508213622251690850834030280842624591161535756068037743983954866883972381520486069559304) (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2972647209344069412564881428893957095404422078675660656084175259931506991288102389130011114061815350351872996730808791029980257658015934923103482029094095342399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349052450753 : Int) * (3271058410217264085403311271925695298043547267612146016632672863573896346132276851094275813337962913072974288051016893396687912495592029441 : Int) * (2972647209344069412564881428893957095404422078675660656084175259931506991288102389130011114061815350351872996730808791029980257658015934923103482029094095342399 : Int) = (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * 1849970804799 * 1606861687564333541882739317506357998024298570635305062980100152224027731013372377551492744746134192126262213823524364217471342671122680122510982401 := rfl
  have hBridge32 : ((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) = N3.frac (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073) (2972647209344069412564881428893957095404422078675660656084175259931506991288102389130011114061815350351872996730808791029980257658015934923103482029094095342399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849970804799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349052450753 : Int) * (-349052450753 : Int) * (3422391978608659761430401 : Int) = (121837613376675490267009 : Int) * 1849970804799 * 1849970804799 := rfl
  have hBridge37 : (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) = N3.frac (121837613376675490267009) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082P04LogY ^ 2) = (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogY) := pow_two q11EdgeS002G004082P04LogY
  have hBridge39 : (q11EdgeS002G004082P04LogY ^ 2) = N3.frac (121837613376675490267009) (3422391978608659761430401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3422391978608659761430401 - (121837613376675490267009 : Int) * 1) * (3422391978608659761430401 : Int) = (3300554365231984271163392 : Int) * 1 * 3422391978608659761430401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2)) = N3.frac (3300554365231984271163392) (3422391978608659761430401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2972647209344069412564881428893957095404422078675660656084175259931506991288102389130011114061815350351872996730808791029980257658015934923103482029094095342399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3422391978608659761430401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2866820570063388033850467491310329951674664878975162951075834227923241875949998203944124756722314787915738581895623683916155567496922665331957213658455063134208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3300554365231984271163392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * 3422391978608659761430401 * (2866820570063388033850467491310329951674664878975162951075834227923241875949998203944124756722314787915738581895623683916155567496922665331957213658455063134208 : Int) = (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * 2972647209344069412564881428893957095404422078675660656084175259931506991288102389130011114061815350351872996730808791029980257658015934923103482029094095342399 * (3300554365231984271163392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))) = N3.frac (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073) (2866820570063388033850467491310329951674664878975162951075834227923241875949998203944124756722314787915738581895623683916155567496922665331957213658455063134208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2866820570063388033850467491310329951674664878975162951075834227923241875949998203944124756722314787915738581895623683916155567496922665331957213658455063134208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * (1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 : Int) = (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * 1 * 2866820570063388033850467491310329951674664878975162951075834227923241875949998203944124756722314787915738581895623683916155567496922665331957213658455063134208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2)))) = N3.frac (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073) (1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G004082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G004082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((11725924641 : Int) * 1099511627776 - (750459177023 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082P04LogUp - q11EdgeS002G004082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750459177023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750459177023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750459177023 : Int) = (1 : Int) * 1099511627776 * (750459177023 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082P04LogUp - q11EdgeS002G004082P04LogDown) / q11EdgeS002G004082P04LogDown) = N3.frac (1) (750459177023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42573939587480287234106243724907519201264726261271508213622251690850834030280842624591161535756068037743983954866883972381520486069559304 : Int) * 1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 - (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * 111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205) * (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) = (-210776403665453086128989550864168975296307349367607835945391700807482191117986011171346245756283872646577656207294565806769066394101496597263037510157458995041857 : Int) * 111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 * 1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) = N3.frac (-210776403665453086128989550864168975296307349367607835945391700807482191117986011171346245756283872646577656207294565806769066394101496597263037510157458995041857) (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210776403665453086128989550864168975296307349367607835945391700807482191117986011171346245756283872646577656207294565806769066394101496597263037510157458995041857 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040) * (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 : Int) = (52859125664631228692313111788585619905710157475529946087718403837090349961952977937097236819627689283155110904527217281684000231738943880040744654317708255051341220193007642511 : Int) * 551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogK : Rat) * L2.lo)) = N3.frac (52859125664631228692313111788585619905710157475529946087718403837090349961952977937097236819627689283155110904527217281684000231738943880040744654317708255051341220193007642511) (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42573939587480287234106243724907519201264726261271508213622251690850834030280842624591161535756068037743983954866883972381520486069559304 : Int) * 1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 + (1141770954642548044200634893886973549495628939877616309375321163603386941934663207590346622495348320260744777575162810533918458469678010186033978619073 : Int) * 111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205) * (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) = (-210776402786289451054227556829680107003337716255973552239627142588484895143378065881655575911716973325159449606521087073893702282984283575610969666911295458355647 : Int) * 111468741039489731203562956615720987387624333363345504663326456822695017233750969158182028919396095984517766160228871507037012663762109205 * 1433410285031694016925233745655164975837332439487581475537917113961620937974999101972062378361157393957869290947811841958077783748461332665978606829227531567104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) = N3.frac (-210776402786289451054227556829680107003337716255973552239627142588484895143378065881655575911716973325159449606521087073893702282984283575610969666911295458355647) (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750459177023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210776402786289451054227556829680107003337716255973552239627142588484895143378065881655575911716973325159449606521087073893702282984283575610969666911295458355647 : Int) * 750459177023 + (1 : Int) * 551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040) * (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) = (-210776402785554083992788732217767709767101036350247075459703629304372097515026018005148260507004991554882996559752067075702354828523800703415289252151171718687167 : Int) * 551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 * 750459177023 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogUp - q11EdgeS002G004082P04LogDown) / q11EdgeS002G004082P04LogDown)) = N3.frac (-210776402785554083992788732217767709767101036350247075459703629304372097515026018005148260507004991554882996559752067075702354828523800703415289252151171718687167) (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210776402785554083992788732217767709767101036350247075459703629304372097515026018005148260507004991554882996559752067075702354828523800703415289252151171718687167 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040) * (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 : Int) = (52859125748544936629296653712668916674112137208187878132423109788925556121461128928913608105211150129122703876222219830322751349407812041447783166689973355769600414305642797169 : Int) * 551862959737202196516214992077238515697372989202718868082098088875224061120374654259244015669045596673779677014907559153859946743157613076401763629252599653335040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogUp - q11EdgeS002G004082P04LogDown) / q11EdgeS002G004082P04LogDown)) + ((q11EdgeS002G004082P04LogK : Rat) * L2.hi)) = N3.frac (52859125748544936629296653712668916674112137208187878132423109788925556121461128928913608105211150129122703876222219830322751349407812041447783166689973355769600414305642797169) (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104303552506 : Int) * 52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 ≤ (52859125664631228692313111788585619905710157475529946087718403837090349961952977937097236819627689283155110904527217281684000231738943880040744654317708255051341220193007642511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40276884733945933280749841524967100907669234556913776804157756719994634717346519781771232406289640134656371317661146080394511172544008275632873178966179242419873910477905985536 rfl
  have hInt115 : (52859125664631228692313111788585619905710157475529946087718403837090349961952977937097236819627689283155110904527217281684000231738943880040744654317708255051341220193007642511 : Int) * 1099511627776 < ((1104303552506 : Int)+1) * 52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12352868353784683910203889256324719208123324990769831068051609971139251726781006907686090255019182179966476908400442126264800765089278493890915619294757461580126089522094014463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogK : Rat) * L2.lo))) = N3.frac (1104303552506) 1099511627776 := root129_rdn_cert (1104303552506 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104303554260 : Int)-1) * 52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 < (52859125748544936629296653712668916674112137208187878132423109788925556121461128928913608105211150129122703876222219830322751349407812041447783166689973355769600414305642797169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44417328454799009809624428358547656078996516938812419170900926107640294713799480260541403785314276653792777089958874186457231209585518542381825994473890414281308697296994566143 rfl
  have hInt119 : (52859125748544936629296653712668916674112137208187878132423109788925556121461128928913608105211150129122703876222219830322751349407812041447783166689973355769600414305642797169 : Int) * 1099511627776 ≤ (1104303554260 : Int) * 52629753087730617190953730781291820115792559547683607872209366691133886444127526689457322661308822314622848226061588206659311937633286769523788798260936704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8212424632931607381329302422744164036796042608871188701308440583493591730328046428915918875994545660830071136102714020202080728047768227141962803787046289718691302703005433856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogUp - q11EdgeS002G004082P04LogDown) / q11EdgeS002G004082P04LogDown)) + ((q11EdgeS002G004082P04LogK : Rat) * L2.hi))) = N3.frac (1104303554260) 1099511627776 := root129_rup_cert (1104303554260 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082P04LogPositive.lo = N3.frac (552151776253) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G004082P04LogPositive.hi = N3.frac (276075888565) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104303552506 : Int) * 549755813888 = (552151776253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogK : Rat) * L2.lo))) = q11EdgeS002G004082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104303554260 : Int) * 274877906944 = (276075888565 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082P04LogY * q11EdgeS002G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P04LogY) * q11EdgeS002G004082P04LogP6) / ((1 : Rat) - (q11EdgeS002G004082P04LogY ^ 2))))) + ((q11EdgeS002G004082P04LogUp - q11EdgeS002G004082P04LogDown) / q11EdgeS002G004082P04LogDown)) + ((q11EdgeS002G004082P04LogK : Rat) * L2.hi))) = q11EdgeS002G004082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082P04LogValue : QI := ⟨((552151776253 : Rat) / 549755813888), ((276075888565 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P04LogValue_exact : logI q11EdgeS002G004082P04LogArgument = q11EdgeS002G004082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P04LogArgument q11EdgeS002G004082P04LogK q11EdgeS002G004082P04LogPositive q11EdgeS002G004082P04LogValue q11EdgeS002G004082P04LogK_exact q11EdgeS002G004082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04LogArgument = N3.frac (110128120890321494672772171068405165338121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (110128120890321494672772171068405165338121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110128120890321494672772171068405165338120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P04LogPositive.lo = N3.frac (552151776253) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G004082P04LogPositive.hi = N3.frac (276075888565) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G004082P04LogValue.lo = N3.frac (552151776253) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G004082P04LogValue.hi = N3.frac (276075888565) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (552151776253 : Int) * 549755813888 = (552151776253 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G004082P04LogPositive.lo = q11EdgeS002G004082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276075888565 : Int) * 274877906944 = (276075888565 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G004082P04LogPositive.hi = q11EdgeS002G004082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P04AtanMagnitude : Rat := ((330521632678978379011 : Rat) / 29724925930000000000)
def q11EdgeS002G004082P04AtanReduced : Rat := ((29724925930000000000 : Rat) / 330521632678978379011)
def q11EdgeS002G004082P04AtanRatio : Rat := ((29724925930000000000 : Rat) / 330521632678978379011)
def q11EdgeS002G004082P04AtanDown : Rat := ((98882791513 : Rat) / 1099511627776)
def q11EdgeS002G004082P04AtanUp : Rat := ((49441395757 : Rat) / 549755813888)
def q11EdgeS002G004082P04AtanIndex : Nat := 0
theorem q11EdgeS002G004082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P04AtanArgument = q11EdgeS002G004082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P04AtanArgument = N3.frac (330521632678978379011) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (330521632678978379011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330521632678978379011 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P04AtanMagnitude = N3.frac (330521632678978379011) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330521632678978379011 : Int) * 29724925930000000000 = (330521632678978379011 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P04AtanArgument = q11EdgeS002G004082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P04AtanMagnitude = q11EdgeS002G004082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P04AtanMagnitude = N3.frac (330521632678978379011) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (330521632678978379011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300796706748978379010 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (330521632678978379011 : Int) = (29724925930000000000 : Int) * 1 * (330521632678978379011 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P04AtanMagnitude) = N3.frac (29724925930000000000) (330521632678978379011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P04AtanReduced = N3.frac (29724925930000000000) (330521632678978379011) := rfl
  have hInt14 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 330521632678978379011 = (29724925930000000000 : Int) * 330521632678978379011 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P04AtanMagnitude) = q11EdgeS002G004082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P04AtanIndex_exact : atIdx q11EdgeS002G004082P04AtanReduced = q11EdgeS002G004082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P04AtanReduced = N3.frac (29724925930000000000) (330521632678978379011) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (330521632678978379011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330521632678978379010 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 330521632678978379011 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92722225238978379010 rfl
  have hBridge13 : q11EdgeS002G004082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P04AtanIndex]
theorem q11EdgeS002G004082P04AtanRatio_exact : (q11EdgeS002G004082P04AtanReduced - (q11EdgeS002G004082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P04AtanReduced * ((q11EdgeS002G004082P04AtanIndex : Rat) / 4)) = q11EdgeS002G004082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P04AtanReduced = N3.frac (29724925930000000000) (330521632678978379011) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 330521632678978379011) * (330521632678978379011 : Int) = (29724925930000000000 : Int) * 330521632678978379011 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P04AtanReduced - ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (330521632678978379011) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330521632678978379011 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P04AtanReduced * ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P04AtanReduced * ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (330521632678978379011 : Int) = (29724925930000000000 : Int) * 330521632678978379011 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P04AtanReduced - ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P04AtanReduced * ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (330521632678978379011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P04AtanRatio = N3.frac (29724925930000000000) (330521632678978379011) := rfl
  have hInt35 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (330521632678978379011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 330521632678978379011 = (29724925930000000000 : Int) * 330521632678978379011 := rfl
  have hBridge38 : ((q11EdgeS002G004082P04AtanReduced - ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P04AtanReduced * ((q11EdgeS002G004082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P04AtanDown_exact : rdn q11EdgeS002G004082P04AtanRatio = q11EdgeS002G004082P04AtanDown := by
  have hBridge1 : q11EdgeS002G004082P04AtanRatio = N3.frac (29724925930000000000) (330521632678978379011) := rfl
  have hInt2 : 0 < (330521632678978379011 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98882791513 : Int) * 330521632678978379011 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83543922100591866357 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((98882791513 : Int)+1) * 330521632678978379011 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246977710578386512653 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P04AtanRatio) = N3.frac (98882791513) 1099511627776 := root129_rdn_cert (98882791513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98882791513 : Int) * 1099511627776 = (98882791513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P04AtanRatio) = q11EdgeS002G004082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P04AtanUp_exact : rup q11EdgeS002G004082P04AtanRatio = q11EdgeS002G004082P04AtanUp := by
  have hBridge1 : q11EdgeS002G004082P04AtanRatio = N3.frac (29724925930000000000) (330521632678978379011) := rfl
  have hInt2 : 0 < (330521632678978379011 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98882791514 : Int)-1) * 330521632678978379011 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83543922100591866356 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (98882791514 : Int) * 330521632678978379011 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246977710578386512654 rfl
  have hBridge5 : (rup q11EdgeS002G004082P04AtanRatio) = N3.frac (98882791514) 1099511627776 := root129_rup_cert (98882791514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P04AtanUp = N3.frac (49441395757) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98882791514 : Int) * 549755813888 = (49441395757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P04AtanRatio) = q11EdgeS002G004082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P04AtanH0 : Rat := ((811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G004082P04AtanH1 : Rat := ((223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G004082P04AtanH2 : Rat := ((110672321003278300467196529173904161980202177504529070554496845394204449183 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G004082P04AtanH3 : Rat := ((13071317795946957059041638568589193307190725745789 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G004082P04AtanH4 : Rat := ((1200925796149480918027765 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G004082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P04AtanP1 : Rat := ((9777806457403424829169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082P04AtanP2 : Rat := ((95605499118440112648288291881256036833230561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082P04AtanP3 : Rat := ((934812066643561173369714312896938774550650137808128387813815033809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082P04AtanP4 : Rat := ((9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082P04AtanP5 : Rat := ((89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082P04AtanP6 : Rat := ((873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082P04AtanH6_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 6 0 = q11EdgeS002G004082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P04AtanH5_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 5 1 = q11EdgeS002G004082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9777806457403424829169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH6)) = q11EdgeS002G004082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P04AtanDown ^ 2) 5 0 q11EdgeS002G004082P04AtanH6 q11EdgeS002G004082P04AtanH5 q11EdgeS002G004082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_397bef5005ca8d15 : q11EdgeS002G004082P04AtanH4 = N3.frac (1200925796149480918027765) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanH4_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 4 2 = q11EdgeS002G004082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH4 = N3.frac (1200925796149480918027765) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_397bef5005ca8d15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9777806457403424829169 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-888891496127584075379 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH5) = N3.frac (-888891496127584075379) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-888891496127584075379 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200925796149480918027765 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH5)) = N3.frac (1200925796149480918027765) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200925796149480918027765 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200925796149480918027765 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH5)) = q11EdgeS002G004082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P04AtanDown ^ 2) 4 1 q11EdgeS002G004082P04AtanH5 q11EdgeS002G004082P04AtanH4 q11EdgeS002G004082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3757ac1bdf429347 : q11EdgeS002G004082P04AtanH3 = N3.frac (13071317795946957059041638568589193307190725745789) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanH3_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 3 3 = q11EdgeS002G004082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH3 = N3.frac (13071317795946957059041638568589193307190725745789) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3757ac1bdf429347
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P04AtanH4 = N3.frac (1200925796149480918027765) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_397bef5005ca8d15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-9777806457403424829169 : Int) * (1200925796149480918027765 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-11742420004452743541646417979621981387523877285 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH4) = N3.frac (-11742420004452743541646417979621981387523877285) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-11742420004452743541646417979621981387523877285 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13071317795946957059041638568589193307190725745789 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH4)) = N3.frac (13071317795946957059041638568589193307190725745789) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13071317795946957059041638568589193307190725745789 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13071317795946957059041638568589193307190725745789 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH4)) = q11EdgeS002G004082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P04AtanDown ^ 2) 3 2 q11EdgeS002G004082P04AtanH4 q11EdgeS002G004082P04AtanH3 q11EdgeS002G004082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a875ca9cab398a6 : q11EdgeS002G004082P04AtanH2 = N3.frac (110672321003278300467196529173904161980202177504529070554496845394204449183) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanH2_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 2 4 = q11EdgeS002G004082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH2 = N3.frac (110672321003278300467196529173904161980202177504529070554496845394204449183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a875ca9cab398a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P04AtanH3 = N3.frac (13071317795946957059041638568589193307190725745789) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3757ac1bdf429347
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-9777806457403424829169 : Int) * (13071317795946957059041638568589193307190725745789 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-127808815551982459310242674579940903385861599726984761432869057446119341 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH3) = N3.frac (-127808815551982459310242674579940903385861599726984761432869057446119341) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-127808815551982459310242674579940903385861599726984761432869057446119341 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110672321003278300467196529173904161980202177504529070554496845394204449183 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH3)) = N3.frac (110672321003278300467196529173904161980202177504529070554496845394204449183) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110672321003278300467196529173904161980202177504529070554496845394204449183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110672321003278300467196529173904161980202177504529070554496845394204449183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH3)) = q11EdgeS002G004082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P04AtanDown ^ 2) 2 3 q11EdgeS002G004082P04AtanH3 q11EdgeS002G004082P04AtanH2 q11EdgeS002G004082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2990453033261555 : q11EdgeS002G004082P04AtanH1 = N3.frac (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanH1_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 1 5 = q11EdgeS002G004082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH1 = N3.frac (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2990453033261555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P04AtanH2 = N3.frac (110672321003278300467196529173904161980202177504529070554496845394204449183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a875ca9cab398a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-9777806457403424829169 : Int) * (110672321003278300467196529173904161980202177504529070554496845394204449183 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1082132534961679246670624618699532403579526768608885661031814280293825211557572109005311516618927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH2) = N3.frac (-1082132534961679246670624618699532403579526768608885661031814280293825211557572109005311516618927) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1082132534961679246670624618699532403579526768608885661031814280293825211557572109005311516618927 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH2)) = N3.frac (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH2)) = q11EdgeS002G004082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P04AtanDown ^ 2) 1 4 q11EdgeS002G004082P04AtanH2 q11EdgeS002G004082P04AtanH1 q11EdgeS002G004082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c72cd577eeb0cedf : q11EdgeS002G004082P04AtanH0 = N3.frac (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanH0_exact : hsum (-q11EdgeS002G004082P04AtanDown ^ 2) 0 6 = q11EdgeS002G004082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge8 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (-9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P04AtanH0 = N3.frac (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c72cd577eeb0cedf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P04AtanH1 = N3.frac (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2990453033261555
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-9777806457403424829169 : Int) * (223196506236733879404806654529103439629704448078839655183407554541039245995409685643405707611721553 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2182372239951420309034649831862634678433111796698243447104141224190062269038351024659855247145403989254086051501020379457 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH1) = N3.frac (-2182372239951420309034649831862634678433111796698243447104141224190062269038351024659855247145403989254086051501020379457) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2182372239951420309034649831862634678433111796698243447104141224190062269038351024659855247145403989254086051501020379457 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH1)) = N3.frac (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P04AtanDown ^ 2)) * q11EdgeS002G004082P04AtanH1)) = q11EdgeS002G004082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P04AtanDown ^ 2) 0 5 q11EdgeS002G004082P04AtanH1 q11EdgeS002G004082P04AtanH0 q11EdgeS002G004082P04AtanH1_exact hBridge33
theorem q11EdgeS002G004082P04AtanP0_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac7d1597e2633604 : q11EdgeS002G004082P04AtanP1 = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanP1_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP1 = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac7d1597e2633604
  have hBridge2 : q11EdgeS002G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge10 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9777806457403424829169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04AtanP0 * (q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9777806457403424829169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9777806457403424829169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P04AtanP0 * (q11EdgeS002G004082P04AtanDown ^ 2)) = q11EdgeS002G004082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04AtanDown ^ 2) 0 q11EdgeS002G004082P04AtanP0 q11EdgeS002G004082P04AtanP1 q11EdgeS002G004082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7117c2950ceeaca3 : q11EdgeS002G004082P04AtanP2 = N3.frac (95605499118440112648288291881256036833230561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanP2_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP2 = N3.frac (95605499118440112648288291881256036833230561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7117c2950ceeaca3
  have hBridge2 : q11EdgeS002G004082P04AtanP1 = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac7d1597e2633604
  have hBridge3 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge10 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9777806457403424829169 : Int) * (9777806457403424829169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (95605499118440112648288291881256036833230561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04AtanP1 * (q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (95605499118440112648288291881256036833230561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95605499118440112648288291881256036833230561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (95605499118440112648288291881256036833230561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P04AtanP1 * (q11EdgeS002G004082P04AtanDown ^ 2)) = q11EdgeS002G004082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04AtanDown ^ 2) 1 q11EdgeS002G004082P04AtanP1 q11EdgeS002G004082P04AtanP2 q11EdgeS002G004082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f7e5a0924cabfda : q11EdgeS002G004082P04AtanP3 = N3.frac (934812066643561173369714312896938774550650137808128387813815033809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanP3_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP3 = N3.frac (934812066643561173369714312896938774550650137808128387813815033809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f7e5a0924cabfda
  have hBridge2 : q11EdgeS002G004082P04AtanP2 = N3.frac (95605499118440112648288291881256036833230561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7117c2950ceeaca3
  have hBridge3 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge10 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95605499118440112648288291881256036833230561 : Int) * (9777806457403424829169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (934812066643561173369714312896938774550650137808128387813815033809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04AtanP2 * (q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (934812066643561173369714312896938774550650137808128387813815033809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (934812066643561173369714312896938774550650137808128387813815033809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (934812066643561173369714312896938774550650137808128387813815033809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P04AtanP2 * (q11EdgeS002G004082P04AtanDown ^ 2)) = q11EdgeS002G004082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04AtanDown ^ 2) 2 q11EdgeS002G004082P04AtanP2 q11EdgeS002G004082P04AtanP3 q11EdgeS002G004082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_889275ea7bef1826 : q11EdgeS002G004082P04AtanP4 = N3.frac (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanP4_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP4 = N3.frac (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_889275ea7bef1826
  have hBridge2 : q11EdgeS002G004082P04AtanP3 = N3.frac (934812066643561173369714312896938774550650137808128387813815033809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f7e5a0924cabfda
  have hBridge3 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge10 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (934812066643561173369714312896938774550650137808128387813815033809 : Int) * (9777806457403424829169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04AtanP3 * (q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P04AtanP3 * (q11EdgeS002G004082P04AtanDown ^ 2)) = q11EdgeS002G004082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04AtanDown ^ 2) 3 q11EdgeS002G004082P04AtanP3 q11EdgeS002G004082P04AtanP4 q11EdgeS002G004082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a6f1103e8a054ea3 : q11EdgeS002G004082P04AtanP5 = N3.frac (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanP5_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP5 = N3.frac (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6f1103e8a054ea3
  have hBridge2 : q11EdgeS002G004082P04AtanP4 = N3.frac (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_889275ea7bef1826
  have hBridge3 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge10 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9140411461686053156739687566469484514093795929634405814034051254334721216105559784374721 : Int) * (9777806457403424829169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04AtanP4 * (q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P04AtanP4 * (q11EdgeS002G004082P04AtanDown ^ 2)) = q11EdgeS002G004082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04AtanDown ^ 2) 4 q11EdgeS002G004082P04AtanP4 q11EdgeS002G004082P04AtanP5 q11EdgeS002G004082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ee521cd7d1db76e : q11EdgeS002G004082P04AtanP6 = N3.frac (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanP6_exact : (q11EdgeS002G004082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P04AtanP6 = N3.frac (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ee521cd7d1db76e
  have hBridge2 : q11EdgeS002G004082P04AtanP5 = N3.frac (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6f1103e8a054ea3
  have hBridge3 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98882791513 : Int) * (98882791513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9777806457403424829169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P04AtanDown ^ 2) = (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanDown) := pow_two q11EdgeS002G004082P04AtanDown
  have hBridge10 : (q11EdgeS002G004082P04AtanDown ^ 2) = N3.frac (9777806457403424829169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89373174213398167595279615739055504012873210466969391413575995282654493856160809930611300088855985294907036849 : Int) * (9777806457403424829169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P04AtanP5 * (q11EdgeS002G004082P04AtanDown ^ 2)) = N3.frac (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P04AtanP5 * (q11EdgeS002G004082P04AtanDown ^ 2)) = q11EdgeS002G004082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P04AtanDown ^ 2) 5 q11EdgeS002G004082P04AtanP5 q11EdgeS002G004082P04AtanP6 q11EdgeS002G004082P04AtanP5_exact hBridge19
def q11EdgeS002G004082P04AtanSeries : QI := ⟨((1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Rat) / (4095 * 2 ^ 520)), ((1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G004082P04AtanShifted : QI := ⟨((1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Rat) / (4095 * 2 ^ 520)), ((1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G004082P04AtanPositive : QI := ⟨((397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937 : Rat) / (78105926513671875 * 2 ^ 520)), ((397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G004082P04AtanValue : QI := ⟨((1628491336789 : Rat) / 1099511627776), ((1628491336791 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_793a2fb68fdfce11 : q11EdgeS002G004082P04AtanSeries.lo = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1da13d827fcc0381 : q11EdgeS002G004082P04AtanSeries.hi = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanSeries_exact : atser q11EdgeS002G004082P04AtanRatio = q11EdgeS002G004082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P04AtanRatio q11EdgeS002G004082P04AtanDown q11EdgeS002G004082P04AtanUp q11EdgeS002G004082P04AtanH0 q11EdgeS002G004082P04AtanP6 q11EdgeS002G004082P04AtanSeries
    q11EdgeS002G004082P04AtanDown_exact q11EdgeS002G004082P04AtanUp_exact q11EdgeS002G004082P04AtanH0_exact q11EdgeS002G004082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04AtanDown = N3.frac (98882791513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P04AtanUp = N3.frac (49441395757) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G004082P04AtanH0 = N3.frac (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c72cd577eeb0cedf
  have hBridge7 : q11EdgeS002G004082P04AtanP6 = N3.frac (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ee521cd7d1db76e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (98882791513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98882791513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (98882791513 : Int) * (811226339357424785432579889349086105735424212944507163094553556086113938666266625283678431036098012913055413119914440033983 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (80216324984534421446508556716222290670521025987203817646813827192275956871499711993996068777877428387915240211352584442278481623986279 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanH0) = N3.frac (80216324984534421446508556716222290670521025987203817646813827192275956871499711993996068777877428387915240211352584442278481623986279) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (98882791513 : Int) * (873873599942405856564424621206919044728777518814055869494517433583114441451140035622652726770430269241726794505130181419543813048481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) = N3.frac (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) / (13 : Rat)) = N3.frac (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((80216324984534421446508556716222290670521025987203817646813827192275956871499711993996068777877428387915240211352584442278481623986279 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanH0) - ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) / (13 : Rat))) = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((80216324984534421446508556716222290670521025987203817646813827192275956871499711993996068777877428387915240211352584442278481623986279 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (86411060991819687122290182271607774332984829024251721557160304081542929871232525318642162721241410126734127221156581738232617249241995684341753 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1260682623569249727737750574870796551733154843943811531165971553165414209853118011253973162305807167102882945152108217481436437337045308902580109977888414920547 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanH0) + ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) / (13 : Rat))) = N3.frac (1260682623569249727737750574870796551733154843943811531165971553165414209853118011253973162305807167102882945152108217481436437337045308902580109977888414920547) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49441395757 : Int) * 1099511627776 - (98882791513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082P04AtanUp - q11EdgeS002G004082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1260682623569249727737750574870796551733154843943811531165971553165414209853118011253973162305807167102882945152108217481436437337045308902580109977888414920547 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanH0) + ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P04AtanUp - q11EdgeS002G004082P04AtanDown)) = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P04AtanSeries.lo = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793a2fb68fdfce11
  have hBridge52 : q11EdgeS002G004082P04AtanSeries.hi = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da13d827fcc0381
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanH0) - ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) / (13 : Rat))) = q11EdgeS002G004082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanH0) + ((q11EdgeS002G004082P04AtanDown * q11EdgeS002G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P04AtanUp - q11EdgeS002G004082P04AtanDown)) = q11EdgeS002G004082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c063d03ae47165b5 : q11EdgeS002G004082P04AtanShifted.lo = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8421dcff83d4ab1 : q11EdgeS002G004082P04AtanShifted.hi = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanShifted_exact : atanS q11EdgeS002G004082P04AtanReduced = q11EdgeS002G004082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P04AtanReduced q11EdgeS002G004082P04AtanRatio q11EdgeS002G004082P04AtanIndex q11EdgeS002G004082P04AtanSeries q11EdgeS002G004082P04AtanShifted
    q11EdgeS002G004082P04AtanIndex_exact q11EdgeS002G004082P04AtanRatio_exact q11EdgeS002G004082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04AtanSeries.lo = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793a2fb68fdfce11
  have hBridge5 : q11EdgeS002G004082P04AtanSeries.hi = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da13d827fcc0381
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P04AtanSeries.lo) = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P04AtanSeries.hi) = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P04AtanShifted.lo = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c063d03ae47165b5
  have hBridge17 : q11EdgeS002G004082P04AtanShifted.hi = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8421dcff83d4ab1
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P04AtanSeries.lo) = q11EdgeS002G004082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P04AtanSeries.hi) = q11EdgeS002G004082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd5788888b7d23f7 : q11EdgeS002G004082P04AtanPositive.lo = N3.frac (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c989490d98a9c5d3 : q11EdgeS002G004082P04AtanPositive.hi = N3.frac (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P04AtanPositive_exact : atanP q11EdgeS002G004082P04AtanMagnitude = q11EdgeS002G004082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P04AtanMagnitude q11EdgeS002G004082P04AtanReduced q11EdgeS002G004082P04AtanShifted q11EdgeS002G004082P04AtanPositive
    q11EdgeS002G004082P04AtanReduced_exact q11EdgeS002G004082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04AtanMagnitude = N3.frac (330521632678978379011) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (330521632678978379011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300796706748978379010 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P04AtanShifted.lo = N3.frac (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c063d03ae47165b5
  have hBridge24 : q11EdgeS002G004082P04AtanShifted.hi = N3.frac (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8421dcff83d4ab1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1260682623582033288051294563058304192389157859965852040560184610028182457602783908524440102520199820594927944774007708764378597457802168362986795506217673191267 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P04AtanShifted.hi) = N3.frac (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1260682623569195288769325728467909508918323731045981750723686274580833198861546639208154285814856422540368563063728374981287108690550222353713087520607279616157 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P04AtanShifted.lo) = N3.frac (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P04AtanPositive.lo = N3.frac (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd5788888b7d23f7
  have hBridge46 : q11EdgeS002G004082P04AtanPositive.hi = N3.frac (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c989490d98a9c5d3
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P04AtanShifted.hi) = q11EdgeS002G004082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P04AtanShifted.lo) = q11EdgeS002G004082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P04AtanValue_exact : atanI q11EdgeS002G004082P04AtanArgument = q11EdgeS002G004082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P04AtanArgument q11EdgeS002G004082P04AtanMagnitude q11EdgeS002G004082P04AtanPositive q11EdgeS002G004082P04AtanValue
    q11EdgeS002G004082P04AtanMagnitude_exact q11EdgeS002G004082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04AtanArgument = N3.frac (330521632678978379011) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (330521632678978379011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330521632678978379011 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P04AtanPositive.lo = N3.frac (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd5788888b7d23f7
  have hBridge10 : q11EdgeS002G004082P04AtanPositive.hi = N3.frac (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c989490d98a9c5d3
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1628491336789 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62807334435027911358113820166670108371016678370627982861182772486674908238329440166383910615740477133549123913726164426315544357527486391490395550722878923646613522703450112 rfl
  have hInt13 : (397070259550648731092746241007171170334298624495403057059332000904812648109146732342613176474885719937724597241594424276932526547281467376610387797778887370019481714301624937 : Int) * 1099511627776 < ((1628491336789 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205283356351666107795966416003510262195526305200299023397498790560398449687213405878555909945751073337108495516321005389339348953580527299577210858847015476353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P04AtanPositive.lo) = N3.frac (1628491336789) 1099511627776 := root129_rdn_cert (1628491336789 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1628491336791 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63949003823973105285538631307489504248039532477335324359003025120441294112298916301866695539919820155283403304771903446401627061186253154590802787563041296898041201645584383 rfl
  have hInt17 : (397070259550893596497871805594496873009697667356396748559009547965446619282812982361299429355847651202376164434273848081972343589729935228123844988058990914562580671642443159 : Int) * 1099511627776 ≤ (1628491336791 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 204141686962720913868541604862690866318503451093591681899678537926632063813243929743073125021571730315374216125275266369253266249921760536476803622006853103101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G004082P04AtanPositive.hi) = N3.frac (1628491336791) 1099511627776 := root129_rup_cert (1628491336791 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P04AtanValue.lo = N3.frac (1628491336789) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082P04AtanValue.hi = N3.frac (1628491336791) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628491336789 : Int) * 1099511627776 = (1628491336789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P04AtanPositive.lo) = q11EdgeS002G004082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628491336791 : Int) * 1099511627776 = (1628491336791 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P04AtanPositive.hi) = q11EdgeS002G004082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P04 : EV := ⟨⟨((-659758392441 : Rat) / 1099511627776), ((-659758390997 : Rat) / 1099511627776)⟩, ⟨((552151776253 : Rat) / 1099511627776), ((276075888565 : Rat) / 549755813888)⟩, ⟨((1628491336789 : Rat) / 1099511627776), ((1628491336791 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082P04AtU_exact : edge q11EdgeS002G004082P04U q11EdgeS002G004082Y = q11EdgeS002G004082P04 := by
  refine q11Edge082_exact q11EdgeS002G004082P04U q11EdgeS002G004082Y q11EdgeS002G004082P04LogArgument q11EdgeS002G004082P04AtanArgument q11EdgeS002G004082P04LogValue q11EdgeS002G004082P04AtanValue q11EdgeS002G004082P04
    q11EdgeS002G004082P04LogArgument_exact q11EdgeS002G004082P04AtanArgument_exact q11EdgeS002G004082P04LogValue_exact q11EdgeS002G004082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P04U = N3.frac (330521632678978379011) (200842443147102445000) := rfl
  have hBridge5 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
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
  have hInt17 : 0 < (200842443147102445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200842443147102444999 rfl
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (330521632678978379011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330521632678978379011 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P04LogValue.lo = N3.frac (552151776253) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G004082P04LogValue.hi = N3.frac (276075888565) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (552151776253 : Int) * (1099511627776 : Int) = (552151776253 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) = N3.frac (552151776253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (276075888565 : Int) * (549755813888 : Int) = (276075888565 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) = N3.frac (276075888565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P04AtanValue.lo = N3.frac (1628491336789) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082P04AtanValue.hi = N3.frac (1628491336791) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((552151776253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547359851523 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) - (1 : Rat)) = N3.frac (-547359851523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (330521632678978379011 : Int) * (-547359851523 : Int) * (220828601591179345519779512320000 : Int) = (-180914271788305150258788179583753 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) - (1 : Rat))) = N3.frac (-180914271788305150258788179583753) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1628491336789 : Int) * (345044689986217727374655488 : Int) = (75635600568280795373078125 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.lo) = N3.frac (75635600568280795373078125) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (16986815507013795809213808640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-180914271788305150258788179583753 : Int) * 345044689986217727374655488 + (75635600568280795373078125 : Int) * 220828601591179345519779512320000) * (16986815507013795809213808640000 : Int) = (-10192883648046572401539859967981 : Int) * 220828601591179345519779512320000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.lo)) = N3.frac (-10192883648046572401539859967981) (16986815507013795809213808640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((276075888565 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273679925323 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) - (1 : Rat)) = N3.frac (-273679925323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (330521632678978379011 : Int) * (-273679925323 : Int) * (110414300795589672759889756160000 : Int) = (-90457135749218839199662070595553 : Int) * 200842443147102445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) - (1 : Rat))) = N3.frac (-90457135749218839199662070595553) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1628491336791 : Int) * (345044689986217727374655488 : Int) = (75635600568373685766609375 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.hi) = N3.frac (75635600568373685766609375) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-90457135749218839199662070595553 : Int) * 345044689986217727374655488 + (75635600568373685766609375 : Int) * 110414300795589672759889756160000) * (110414300795589672759889756160000 : Int) = (-66253743567339259754347070595553 : Int) * 110414300795589672759889756160000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.hi)) = N3.frac (-66253743567339259754347070595553) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (16986815507013795809213808640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-659758392441 : Int) * 16986815507013795809213808640000 ≤ (-10192883648046572401539859967981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4212379621796202043507939999744 rfl
  have hInt80 : (-10192883648046572401539859967981 : Int) * 1099511627776 < ((-659758392441 : Int)+1) * 16986815507013795809213808640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12774435885217593765705868640255 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.lo))) = N3.frac (-659758392441) 1099511627776 := root129_rdn_cert (-659758392441 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110414300795589672759889756160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-659758390997 : Int)-1) * 110414300795589672759889756160000 < (-66253743567339259754347070595553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88555232957182033410494270799871 rfl
  have hInt84 : (-66253743567339259754347070595553 : Int) * 1099511627776 ≤ (-659758390997 : Int) * 110414300795589672759889756160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21859067838407639349395485360128 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.hi))) = N3.frac (-659758390997) 1099511627776 := root129_rup_cert (-659758390997 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P04.g.lo = N3.frac (-659758392441) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-659758392441 : Int) * 1099511627776 = (-659758392441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.lo))) = q11EdgeS002G004082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P04.g.hi = N3.frac (-659758390997) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-659758390997 : Int) * 1099511627776 = (-659758390997 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P04AtanValue.hi))) = q11EdgeS002G004082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P04.l.lo = N3.frac (552151776253) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (552151776253 : Int) * 1099511627776 = (552151776253 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.lo) = q11EdgeS002G004082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P04.l.hi = N3.frac (276075888565) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (276075888565 : Int) * 549755813888 = (276075888565 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P04LogValue.hi) = q11EdgeS002G004082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P04.a.lo = N3.frac (1628491336789) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1628491336789 : Int) * 1099511627776 = (1628491336789 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082P04AtanValue.lo = q11EdgeS002G004082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P04.a.hi = N3.frac (1628491336791) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1628491336791 : Int) * 1099511627776 = (1628491336791 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082P04AtanValue.hi = q11EdgeS002G004082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P04_exact : edge (q11EdgeS002G004082X - pinnedEdge 4) q11EdgeS002G004082Y = q11EdgeS002G004082P04 := by
  rw [q11EdgeS002G004082P04U_exact]
  exact q11EdgeS002G004082P04AtU_exact

end Li2Lean.P0.Q11Data
end
