/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082E2U : Rat := ((1945702831762580800849 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082E2LogArgument : Rat := ((4838105756282367399840322484861502199120801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082E2AtanArgument : Rat := ((1945702831762580800849 : Rat) / 1025839288950000000000)
theorem q11EdgeS002G036082E2U_exact : q11EdgeS002G036082X - 2 = q11EdgeS002G036082E2U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 1 - (2 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (1945702831762580800849 : Int) * 5040134484344442005000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082X - (2 : Rat)) = N3.frac (1945702831762580800849) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082E2U = N3.frac (1945702831762580800849) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1945702831762580800849 : Int) * 5040134484344442005000 = (1945702831762580800849 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X - (2 : Rat)) = q11EdgeS002G036082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082E2LogArgument_exact : q11EdgeS002G036082E2U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082E2LogArgument := by
  have hBridge1 : q11EdgeS002G036082E2U = N3.frac (1945702831762580800849) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1945702831762580800849 : Int) * (1945702831762580800849 : Int) * (25402955620278014310395841134808420025000000 : Int) = (3785759509528925807737822484861502199120801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082E2U * q11EdgeS002G036082E2U) = N3.frac (3785759509528925807737822484861502199120801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2U ^ 2) = (q11EdgeS002G036082E2U * q11EdgeS002G036082E2U) := pow_two q11EdgeS002G036082E2U
  have hBridge8 : (q11EdgeS002G036082E2U ^ 2) = N3.frac (3785759509528925807737822484861502199120801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3785759509528925807737822484861502199120801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (4838105756282367399840322484861502199120801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082E2U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (4838105756282367399840322484861502199120801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082E2LogArgument = N3.frac (4838105756282367399840322484861502199120801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4838105756282367399840322484861502199120801 : Int) * 25402955620278014310395841134808420025000000 = (4838105756282367399840322484861502199120801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082E2U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082E2AtanArgument_exact : q11EdgeS002G036082E2U / q11EdgeS002G036082Y = q11EdgeS002G036082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G036082E2U = N3.frac (1945702831762580800849) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1945702831762580800849 : Int) * 1008026896868888401 * (1025839288950000000000 : Int) = (1945702831762580800849 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082E2U / q11EdgeS002G036082Y) = N3.frac (1945702831762580800849) (1025839288950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082E2AtanArgument = N3.frac (1945702831762580800849) (1025839288950000000000) := rfl
  have hInt10 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1945702831762580800849 : Int) * 1025839288950000000000 = (1945702831762580800849 : Int) * 1025839288950000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082E2U / q11EdgeS002G036082Y) = q11EdgeS002G036082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082E2LogK : Int := -2
def q11EdgeS002G036082E2LogDown : Rat := ((52351718585 : Rat) / 68719476736)
def q11EdgeS002G036082E2LogUp : Rat := ((837627497361 : Rat) / 1099511627776)
def q11EdgeS002G036082E2LogY : Rat := ((-16367758151 : Rat) / 121071195321)
theorem q11EdgeS002G036082E2LogK_exact : logRed q11EdgeS002G036082E2LogArgument = q11EdgeS002G036082E2LogK := by
  have hBridge1 : q11EdgeS002G036082E2LogArgument = N3.frac (4838105756282367399840322484861502199120801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6122086200916759369155790494822150656519201 : Int) * 4838105756282367399840322484861502199120801 + (-1165978515723126899276361085357294535237647 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082E2LogArgument.num = (4838105756282367399840322484861502199120801 : Int) ∧ q11EdgeS002G036082E2LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (6122086200916759369155790494822150656519201) (-1165978515723126899276361085357294535237647) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4838105756282367399840322484861502199120801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4838105756282367399840322484861502199120801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4838105756282367399840322484861502199120801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3175369452534751788799480141851052503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4838105756282367399840322484861502199120801 : Int) * 8 * (3175369452534751788799480141851052503125000 : Int) = (4838105756282367399840322484861502199120801 : Int) * 25402955620278014310395841134808420025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G036082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4838105756282367399840322484861502199120801) (3175369452534751788799480141851052503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3175369452534751788799480141851052503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3175369452534751788799480141851052503124999 rfl
  have hInt42 : (4 : Int) * 3175369452534751788799480141851052503125000 < (4838105756282367399840322484861502199120801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1812839458708095044323046887180296584862402 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G036082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4838105756282367399840322484861502199120801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G036082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G036082E2LogDown_exact : rdn (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK) = q11EdgeS002G036082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G036082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G036082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G036082E2LogArgument = N3.frac (4838105756282367399840322484861502199120801) (25402955620278014310395841134808420025000000) := rfl
  have hInt11 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4838105756282367399840322484861502199120801 : Int) * 4 * (6350738905069503577598960283702105006250000 : Int) = (4838105756282367399840322484861502199120801 : Int) * 25402955620278014310395841134808420025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK) = N3.frac (4838105756282367399840322484861502199120801) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6350738905069503577598960283702105006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (837627497360 : Int) * 6350738905069503577598960283702105006250000 ≤ (4838105756282367399840322484861502199120801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2306419523525957635413588722800925070968576 rfl
  have hInt19 : (4838105756282367399840322484861502199120801 : Int) * 1099511627776 < ((837627497360 : Int)+1) * 6350738905069503577598960283702105006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4044319381543545942185371560901179935281423 rfl
  have hBridge20 : (rdn (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK)) = N3.frac (837627497360) 1099511627776 := root129_rdn_cert (837627497360 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G036082E2LogDown = N3.frac (52351718585) (68719476736) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (837627497360 : Int) * 68719476736 = (52351718585 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK)) = q11EdgeS002G036082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G036082E2LogUp_exact : rup (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK) = q11EdgeS002G036082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G036082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G036082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G036082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G036082E2LogArgument = N3.frac (4838105756282367399840322484861502199120801) (25402955620278014310395841134808420025000000) := rfl
  have hInt18 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4838105756282367399840322484861502199120801 : Int) * 4 * (6350738905069503577598960283702105006250000 : Int) = (4838105756282367399840322484861502199120801 : Int) * 25402955620278014310395841134808420025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK) = N3.frac (4838105756282367399840322484861502199120801) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6350738905069503577598960283702105006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((837627497361 : Int)-1) * 6350738905069503577598960283702105006250000 < (4838105756282367399840322484861502199120801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2306419523525957635413588722800925070968575 rfl
  have hInt26 : (4838105756282367399840322484861502199120801 : Int) * 1099511627776 ≤ (837627497361 : Int) * 6350738905069503577598960283702105006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4044319381543545942185371560901179935281424 rfl
  have hBridge27 : (rup (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK)) = N3.frac (837627497361) 1099511627776 := root129_rup_cert (837627497361 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G036082E2LogUp = N3.frac (837627497361) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (837627497361 : Int) * 1099511627776 = (837627497361 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G036082E2LogArgument / pow2z q11EdgeS002G036082E2LogK)) = q11EdgeS002G036082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G036082E2LogY_exact : logCoordinate q11EdgeS002G036082E2LogDown = q11EdgeS002G036082E2LogY := by
  have hBridge1 : q11EdgeS002G036082E2LogDown = N3.frac (52351718585) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((52351718585 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16367758151 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082E2LogDown - (1 : Rat)) = N3.frac (-16367758151) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((52351718585 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (121071195321 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082E2LogDown + (1 : Rat)) = N3.frac (121071195321) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16367758151 : Int) * 68719476736 * (121071195321 : Int) = (-16367758151 : Int) * 68719476736 * (121071195321 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082E2LogDown - (1 : Rat)) / (q11EdgeS002G036082E2LogDown + (1 : Rat))) = N3.frac (-16367758151) (121071195321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082E2LogDown = ((q11EdgeS002G036082E2LogDown - (1 : Rat)) / (q11EdgeS002G036082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082E2LogDown = N3.frac (-16367758151) (121071195321) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt23 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16367758151 : Int) * 121071195321 = (-16367758151 : Int) * 121071195321 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082E2LogDown = q11EdgeS002G036082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082E2LogH0 : Rat := ((87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284 : Rat) / 86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795)
def q11EdgeS002G036082E2LogH1 : Rat := ((1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289 : Rat) / 5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995)
def q11EdgeS002G036082E2LogH2 : Rat := ((81908337018003553624614250456578670419626378063447196619129275387424 : Rat) / 404188968155418840663763583635216677697010413689263862767698852383195)
def q11EdgeS002G036082E2LogH3 : Rat := ((799200726671216473054509858429323685980070557 : Rat) / 5514838402469545441291047562218125136023710479)
def q11EdgeS002G036082E2LogH4 : Rat := ((6061174417148877691580 : Rat) / 53746859233671018407817)
def q11EdgeS002G036082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082E2LogP1 : Rat := ((267903506889626938801 : Rat) / 14658234336455732293041)
def q11EdgeS002G036082E2LogP2 : Rat := ((71772289003760388665106762852438199317601 : Rat) / 214863833862449822387962892034472407897027681)
def q11EdgeS002G036082E2LogP3 : Rat := ((19228047921603217064460790178319662445769373547060064789136401 : Rat) / 3149524427185081875302053898456233852184496730046211917670380667921)
def q11EdgeS002G036082E2LogP4 : Rat := ((5151261468839304404062874121511981013990238260338495811507305091758049982068395201 : Rat) / 46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761)
def q11EdgeS002G036082E2LogP5 : Rat := ((1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001 : Rat) / 676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201)
def q11EdgeS002G036082E2LogP6 : Rat := ((369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801 : Rat) / 9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241)
theorem q11EdgeS002G036082E2LogH6_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 6 0 = q11EdgeS002G036082E2LogH6 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082E2LogH5_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 5 1 = q11EdgeS002G036082E2LogH5 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267903506889626938801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14658234336455732293041 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH6)) = q11EdgeS002G036082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 5 0 q11EdgeS002G036082E2LogH6 q11EdgeS002G036082E2LogH5 q11EdgeS002G036082E2LogH6_exact hBridge32
theorem q11EdgeS002G036082E2LogH4_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 4 2 = q11EdgeS002G036082E2LogH4 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH4 = N3.frac (6061174417148877691580) (53746859233671018407817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161240577701013055223451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267903506889626938801 : Int) * (1 : Int) * (161240577701013055223451 : Int) = (267903506889626938801 : Int) * 14658234336455732293041 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH5) = N3.frac (267903506889626938801) (161240577701013055223451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161240577701013055223451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53746859233671018407817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161240577701013055223451 + (267903506889626938801 : Int) * 9) * (53746859233671018407817 : Int) = (6061174417148877691580 : Int) * 9 * 161240577701013055223451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH5)) = N3.frac (6061174417148877691580) (53746859233671018407817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53746859233671018407817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53746859233671018407817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6061174417148877691580 : Int) * 53746859233671018407817 = (6061174417148877691580 : Int) * 53746859233671018407817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH5)) = q11EdgeS002G036082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 4 1 q11EdgeS002G036082E2LogH5 q11EdgeS002G036082E2LogH4 q11EdgeS002G036082E2LogH5_exact hBridge32
theorem q11EdgeS002G036082E2LogH3_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 3 3 = q11EdgeS002G036082E2LogH3 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH3 = N3.frac (799200726671216473054509858429323685980070557) (5514838402469545441291047562218125136023710479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E2LogH4 = N3.frac (6061174417148877691580) (53746859233671018407817) := rfl
  have hInt19 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53746859233671018407817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (787834057495649348755863937459732162289101497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267903506889626938801 : Int) * (6061174417148877691580 : Int) * (787834057495649348755863937459732162289101497 : Int) = (1623809882223874899806560138513074812995580 : Int) * 14658234336455732293041 * 53746859233671018407817 := rfl
  have hBridge23 : ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH4) = N3.frac (1623809882223874899806560138513074812995580) (787834057495649348755863937459732162289101497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (787834057495649348755863937459732162289101497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5514838402469545441291047562218125136023710479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 787834057495649348755863937459732162289101497 + (1623809882223874899806560138513074812995580 : Int) * 7) * (5514838402469545441291047562218125136023710479 : Int) = (799200726671216473054509858429323685980070557 : Int) * 7 * 787834057495649348755863937459732162289101497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH4)) = N3.frac (799200726671216473054509858429323685980070557) (5514838402469545441291047562218125136023710479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5514838402469545441291047562218125136023710479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5514838402469545441291047562218125136023710479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (799200726671216473054509858429323685980070557 : Int) * 5514838402469545441291047562218125136023710479 = (799200726671216473054509858429323685980070557 : Int) * 5514838402469545441291047562218125136023710479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH4)) = q11EdgeS002G036082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 3 2 q11EdgeS002G036082E2LogH4 q11EdgeS002G036082E2LogH3 q11EdgeS002G036082E2LogH4_exact hBridge32
theorem q11EdgeS002G036082E2LogH2_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 2 4 = q11EdgeS002G036082E2LogH2 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH2 = N3.frac (81908337018003553624614250456578670419626378063447196619129275387424) (404188968155418840663763583635216677697010413689263862767698852383195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E2LogH3 = N3.frac (799200726671216473054509858429323685980070557) (5514838402469545441291047562218125136023710479) := rfl
  have hInt19 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5514838402469545441291047562218125136023710479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80837793631083768132752716727043335539402082737852772553539770476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267903506889626938801 : Int) * (799200726671216473054509858429323685980070557 : Int) * (80837793631083768132752716727043335539402082737852772553539770476639 : Int) = (214108677383957098372306745907066976044859065118884813117900982157 : Int) * 14658234336455732293041 * 5514838402469545441291047562218125136023710479 := rfl
  have hBridge23 : ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH3) = N3.frac (214108677383957098372306745907066976044859065118884813117900982157) (80837793631083768132752716727043335539402082737852772553539770476639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80837793631083768132752716727043335539402082737852772553539770476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404188968155418840663763583635216677697010413689263862767698852383195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80837793631083768132752716727043335539402082737852772553539770476639 + (214108677383957098372306745907066976044859065118884813117900982157 : Int) * 5) * (404188968155418840663763583635216677697010413689263862767698852383195 : Int) = (81908337018003553624614250456578670419626378063447196619129275387424 : Int) * 5 * 80837793631083768132752716727043335539402082737852772553539770476639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH3)) = N3.frac (81908337018003553624614250456578670419626378063447196619129275387424) (404188968155418840663763583635216677697010413689263862767698852383195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404188968155418840663763583635216677697010413689263862767698852383195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404188968155418840663763583635216677697010413689263862767698852383195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81908337018003553624614250456578670419626378063447196619129275387424 : Int) * 404188968155418840663763583635216677697010413689263862767698852383195 = (81908337018003553624614250456578670419626378063447196619129275387424 : Int) * 404188968155418840663763583635216677697010413689263862767698852383195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH3)) = q11EdgeS002G036082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 2 3 q11EdgeS002G036082E2LogH3 q11EdgeS002G036082E2LogH2 q11EdgeS002G036082E2LogH3_exact hBridge32
theorem q11EdgeS002G036082E2LogH1_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 1 5 = q11EdgeS002G036082E2LogH1 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH1 = N3.frac (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289) (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E2LogH2 = N3.frac (81908337018003553624614250456578670419626378063447196619129275387424) (404188968155418840663763583635216677697010413689263862767698852383195) := rfl
  have hInt19 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404188968155418840663763583635216677697010413689263862767698852383195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267903506889626938801 : Int) * (81908337018003553624614250456578670419626378063447196619129275387424 : Int) * (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) = (21943530730620600260100295830484750088403597030521899246871707625311531889539326413038624 : Int) * 14658234336455732293041 * 404188968155418840663763583635216677697010413689263862767698852383195 := rfl
  have hBridge23 : ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH2) = N3.frac (21943530730620600260100295830484750088403597030521899246871707625311531889539326413038624) (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 + (21943530730620600260100295830484750088403597030521899246871707625311531889539326413038624 : Int) * 3) * (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) = (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289 : Int) * 3 * 5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH2)) = N3.frac (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289) (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289 : Int) * 5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 = (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289 : Int) * 5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH2)) = q11EdgeS002G036082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 1 4 q11EdgeS002G036082E2LogH2 q11EdgeS002G036082E2LogH1 q11EdgeS002G036082E2LogH2_exact hBridge32
theorem q11EdgeS002G036082E2LogH0_exact : hsum (q11EdgeS002G036082E2LogY ^ 2) 0 6 = q11EdgeS002G036082E2LogH0 := by
  have hBridge1 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt2 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge6 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge8 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E2LogH0 = N3.frac (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284) (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E2LogH1 = N3.frac (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289) (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995) := rfl
  have hInt19 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (267903506889626938801 : Int) * (1996842401208078266912846012148355282176854373529614028129051556403166505585225201400987289 : Int) * (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) = (534961081989547595883136175918355574679040365869970704781274665778679897846504021801760771521094252412181900489 : Int) * 14658234336455732293041 * 5924696611432372999958237148953611596265352329497276386646539546333564921087057624963845995 := rfl
  have hBridge23 : ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH1) = N3.frac (534961081989547595883136175918355574679040365869970704781274665778679897846504021801760771521094252412181900489) (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 + (534961081989547595883136175918355574679040365869970704781274665778679897846504021801760771521094252412181900489 : Int) * 1) * (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) = (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284 : Int) * 1 * 86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH1)) = N3.frac (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284) (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284 : Int) * 86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 = (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284 : Int) * 86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082E2LogY ^ 2) * q11EdgeS002G036082E2LogH1)) = q11EdgeS002G036082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 0 5 q11EdgeS002G036082E2LogH1 q11EdgeS002G036082E2LogH0 q11EdgeS002G036082E2LogH1_exact hBridge32
theorem q11EdgeS002G036082E2LogP0_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082E2LogP0 := by
  have hBridge1 : q11EdgeS002G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082E2LogP1_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082E2LogP1 := by
  have hBridge1 : q11EdgeS002G036082E2LogP1 = N3.frac (267903506889626938801) (14658234336455732293041) := rfl
  have hBridge2 : q11EdgeS002G036082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt4 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge8 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge10 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (267903506889626938801 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 1 * 14658234336455732293041 := rfl
  have hBridge15 : (q11EdgeS002G036082E2LogP0 * (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267903506889626938801 : Int) * 14658234336455732293041 = (267903506889626938801 : Int) * 14658234336455732293041 := rfl
  have hBridge19 : (q11EdgeS002G036082E2LogP0 * (q11EdgeS002G036082E2LogY ^ 2)) = q11EdgeS002G036082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 0 q11EdgeS002G036082E2LogP0 q11EdgeS002G036082E2LogP1 q11EdgeS002G036082E2LogP0_exact hBridge19
theorem q11EdgeS002G036082E2LogP2_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082E2LogP2 := by
  have hBridge1 : q11EdgeS002G036082E2LogP2 = N3.frac (71772289003760388665106762852438199317601) (214863833862449822387962892034472407897027681) := rfl
  have hBridge2 : q11EdgeS002G036082E2LogP1 = N3.frac (267903506889626938801) (14658234336455732293041) := rfl
  have hBridge3 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt4 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge8 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge10 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge9.trans hBridge8
  have hInt11 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214863833862449822387962892034472407897027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267903506889626938801 : Int) * (267903506889626938801 : Int) * (214863833862449822387962892034472407897027681 : Int) = (71772289003760388665106762852438199317601 : Int) * 14658234336455732293041 * 14658234336455732293041 := rfl
  have hBridge15 : (q11EdgeS002G036082E2LogP1 * (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (71772289003760388665106762852438199317601) (214863833862449822387962892034472407897027681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214863833862449822387962892034472407897027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214863833862449822387962892034472407897027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71772289003760388665106762852438199317601 : Int) * 214863833862449822387962892034472407897027681 = (71772289003760388665106762852438199317601 : Int) * 214863833862449822387962892034472407897027681 := rfl
  have hBridge19 : (q11EdgeS002G036082E2LogP1 * (q11EdgeS002G036082E2LogY ^ 2)) = q11EdgeS002G036082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 1 q11EdgeS002G036082E2LogP1 q11EdgeS002G036082E2LogP2 q11EdgeS002G036082E2LogP1_exact hBridge19
theorem q11EdgeS002G036082E2LogP3_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082E2LogP3 := by
  have hBridge1 : q11EdgeS002G036082E2LogP3 = N3.frac (19228047921603217064460790178319662445769373547060064789136401) (3149524427185081875302053898456233852184496730046211917670380667921) := rfl
  have hBridge2 : q11EdgeS002G036082E2LogP2 = N3.frac (71772289003760388665106762852438199317601) (214863833862449822387962892034472407897027681) := rfl
  have hBridge3 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt4 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge8 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge10 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge9.trans hBridge8
  have hInt11 : (214863833862449822387962892034472407897027681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3149524427185081875302053898456233852184496730046211917670380667921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71772289003760388665106762852438199317601 : Int) * (267903506889626938801 : Int) * (3149524427185081875302053898456233852184496730046211917670380667921 : Int) = (19228047921603217064460790178319662445769373547060064789136401 : Int) * 214863833862449822387962892034472407897027681 * 14658234336455732293041 := rfl
  have hBridge15 : (q11EdgeS002G036082E2LogP2 * (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (19228047921603217064460790178319662445769373547060064789136401) (3149524427185081875302053898456233852184496730046211917670380667921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3149524427185081875302053898456233852184496730046211917670380667921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3149524427185081875302053898456233852184496730046211917670380667921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19228047921603217064460790178319662445769373547060064789136401 : Int) * 3149524427185081875302053898456233852184496730046211917670380667921 = (19228047921603217064460790178319662445769373547060064789136401 : Int) * 3149524427185081875302053898456233852184496730046211917670380667921 := rfl
  have hBridge19 : (q11EdgeS002G036082E2LogP2 * (q11EdgeS002G036082E2LogY ^ 2)) = q11EdgeS002G036082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 2 q11EdgeS002G036082E2LogP2 q11EdgeS002G036082E2LogP3 q11EdgeS002G036082E2LogP2_exact hBridge19
theorem q11EdgeS002G036082E2LogP4_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082E2LogP4 := by
  have hBridge1 : q11EdgeS002G036082E2LogP4 = N3.frac (5151261468839304404062874121511981013990238260338495811507305091758049982068395201) (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761) := rfl
  have hBridge2 : q11EdgeS002G036082E2LogP3 = N3.frac (19228047921603217064460790178319662445769373547060064789136401) (3149524427185081875302053898456233852184496730046211917670380667921) := rfl
  have hBridge3 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt4 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge8 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge10 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge9.trans hBridge8
  have hInt11 : (3149524427185081875302053898456233852184496730046211917670380667921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19228047921603217064460790178319662445769373547060064789136401 : Int) * (267903506889626938801 : Int) * (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 : Int) = (5151261468839304404062874121511981013990238260338495811507305091758049982068395201 : Int) * 3149524427185081875302053898456233852184496730046211917670380667921 * 14658234336455732293041 := rfl
  have hBridge15 : (q11EdgeS002G036082E2LogP3 * (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (5151261468839304404062874121511981013990238260338495811507305091758049982068395201) (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5151261468839304404062874121511981013990238260338495811507305091758049982068395201 : Int) * 46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 = (5151261468839304404062874121511981013990238260338495811507305091758049982068395201 : Int) * 46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 := rfl
  have hBridge19 : (q11EdgeS002G036082E2LogP3 * (q11EdgeS002G036082E2LogY ^ 2)) = q11EdgeS002G036082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 3 q11EdgeS002G036082E2LogP3 q11EdgeS002G036082E2LogP4 q11EdgeS002G036082E2LogP3_exact hBridge19
theorem q11EdgeS002G036082E2LogP5_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082E2LogP5 := by
  have hBridge1 : q11EdgeS002G036082E2LogP5 = N3.frac (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001) (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201) := rfl
  have hBridge2 : q11EdgeS002G036082E2LogP4 = N3.frac (5151261468839304404062874121511981013990238260338495811507305091758049982068395201) (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761) := rfl
  have hBridge3 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt4 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge8 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge10 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge9.trans hBridge8
  have hInt11 : (46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5151261468839304404062874121511981013990238260338495811507305091758049982068395201 : Int) * (267903506889626938801 : Int) * (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 : Int) = (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001 : Int) * 46166467102070438960713536225612557892976771398680075740102905555845960424054994480237761 * 14658234336455732293041 := rfl
  have hBridge15 : (q11EdgeS002G036082E2LogP4 * (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001) (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001 : Int) * 676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 = (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001 : Int) * 676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 := rfl
  have hBridge19 : (q11EdgeS002G036082E2LogP4 * (q11EdgeS002G036082E2LogY ^ 2)) = q11EdgeS002G036082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 4 q11EdgeS002G036082E2LogP4 q11EdgeS002G036082E2LogP5 q11EdgeS002G036082E2LogP4_exact hBridge19
theorem q11EdgeS002G036082E2LogP6_exact : (q11EdgeS002G036082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082E2LogP6 := by
  have hBridge1 : q11EdgeS002G036082E2LogP6 = N3.frac (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801) (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241) := rfl
  have hBridge2 : q11EdgeS002G036082E2LogP5 = N3.frac (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001) (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201) := rfl
  have hBridge3 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hInt4 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge8 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge10 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge9.trans hBridge8
  have hInt11 : (676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1380041012407460371936737849166382026507925650841391392310685897541837432349234627038134070876309094001 : Int) * (267903506889626938801 : Int) * (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 : Int) = (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801 : Int) * 676718893268422874978551763108521243517246155089966698791526358109863074925052378669143141103929048779405721201 * 14658234336455732293041 := rfl
  have hBridge15 : (q11EdgeS002G036082E2LogP5 * (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801) (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801 : Int) * 9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 = (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801 : Int) * 9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 := rfl
  have hBridge19 : (q11EdgeS002G036082E2LogP5 * (q11EdgeS002G036082E2LogY ^ 2)) = q11EdgeS002G036082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2LogY ^ 2) 5 q11EdgeS002G036082E2LogP5 q11EdgeS002G036082E2LogP6 q11EdgeS002G036082E2LogP5_exact hBridge19
def q11EdgeS002G036082E2LogPositive : QI := ⟨((-1823366596399 : Rat) / 1099511627776), ((-911683298187 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082E2LogPositive_exact : logPos q11EdgeS002G036082E2LogArgument q11EdgeS002G036082E2LogK = q11EdgeS002G036082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082E2LogArgument q11EdgeS002G036082E2LogK q11EdgeS002G036082E2LogDown q11EdgeS002G036082E2LogUp q11EdgeS002G036082E2LogY q11EdgeS002G036082E2LogH0 q11EdgeS002G036082E2LogP6 q11EdgeS002G036082E2LogPositive
    q11EdgeS002G036082E2LogDown_exact q11EdgeS002G036082E2LogUp_exact q11EdgeS002G036082E2LogY_exact q11EdgeS002G036082E2LogH0_exact q11EdgeS002G036082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E2LogDown = N3.frac (52351718585) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G036082E2LogUp = N3.frac (837627497361) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082E2LogY = N3.frac (-16367758151) (121071195321) := rfl
  have hBridge7 : q11EdgeS002G036082E2LogH0 = N3.frac (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284) (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795) := rfl
  have hBridge8 : q11EdgeS002G036082E2LogP6 = N3.frac (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801) (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (52351718585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52351718584 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (121071195321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121071195320 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16367758151 : Int) * 1 < (0 : Int) * 121071195321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16367758150 rfl
  have hBridge16 : q11EdgeS002G036082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082E2LogY) = N3.frac (16367758151) (121071195321) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16367758151) (121071195321))
  have hInt18 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16367758151 : Int) * (87380552384770483218130612441511915159392296935749030383027157289877774513228225951008463879858655512435916121284 : Int) * (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) = (-1430223748534709564957766042772178660113763732376718515342139405785756013582631352632888511339545593491574047959298495585884 : Int) * 121071195321 * 86845591302780935622247476265593559584713256569879059678245882624099094615381721929206703108337561260023734220795 := rfl
  have hBridge22 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0) = N3.frac (-1430223748534709564957766042772178660113763732376718515342139405785756013582631352632888511339545593491574047959298495585884) (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1430223748534709564957766042772178660113763732376718515342139405785756013582631352632888511339545593491574047959298495585884 : Int) * (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) = (-2860447497069419129915532085544357320227527464753437030684278811571512027165262705265777022679091186983148095918596991171768 : Int) * 1 * 10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) = N3.frac (-2860447497069419129915532085544357320227527464753437030684278811571512027165262705265777022679091186983148095918596991171768) (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1200966220489499333937954970123870887877312697973323673554125800532287965842492071172675530499353265711245186375574232927993076146309431434374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16367758151 : Int) * (369717826875469795485797909975369902620779530610493336640786787541081774759183738765762044493059857587262694315587383232801 : Int) * (1200966220489499333937954970123870887877312697973323673554125800532287965842492071172675530499353265711245186375574232927993076146309431434374361 : Int) = (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * 121071195321 * 9919504117435518103551828813482297244604674815138506379611312605587618255926743029340637284376425766892054837678149869036206078462241 := rfl
  have hBridge32 : ((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) = N3.frac (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951) (1200966220489499333937954970123870887877312697973323673554125800532287965842492071172675530499353265711245186375574232927993076146309431434374361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (121071195321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16367758151 : Int) * (-16367758151 : Int) * (14658234336455732293041 : Int) = (267903506889626938801 : Int) * 121071195321 * 121071195321 := rfl
  have hBridge37 : (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) = N3.frac (267903506889626938801) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082E2LogY ^ 2) = (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogY) := pow_two q11EdgeS002G036082E2LogY
  have hBridge39 : (q11EdgeS002G036082E2LogY ^ 2) = N3.frac (267903506889626938801) (14658234336455732293041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14658234336455732293041 - (267903506889626938801 : Int) * 1) * (14658234336455732293041 : Int) = (14390330829566105354240 : Int) * 1 * 14658234336455732293041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2)) = N3.frac (14390330829566105354240) (14658234336455732293041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1200966220489499333937954970123870887877312697973323673554125800532287965842492071172675530499353265711245186375574232927993076146309431434374361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14658234336455732293041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1179016573980920372757037951556889741508465606994429763242246725104819390990535392905379871532252681372995960363142182013076546841826076697559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14390330829566105354240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * 14658234336455732293041 * (1179016573980920372757037951556889741508465606994429763242246725104819390990535392905379871532252681372995960363142182013076546841826076697559040 : Int) = (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * 1200966220489499333937954970123870887877312697973323673554125800532287965842492071172675530499353265711245186375574232927993076146309431434374361 * (14390330829566105354240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))) = N3.frac (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951) (1179016573980920372757037951556889741508465606994429763242246725104819390990535392905379871532252681372995960363142182013076546841826076697559040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1179016573980920372757037951556889741508465606994429763242246725104819390990535392905379871532252681372995960363142182013076546841826076697559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * (589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 : Int) = (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * 1 * 1179016573980920372757037951556889741508465606994429763242246725104819390990535392905379871532252681372995960363142182013076546841826076697559040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2)))) = N3.frac (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951) (589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G036082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G036082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G036082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G036082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((837627497361 : Int) * 68719476736 - (52351718585 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G036082E2LogUp - q11EdgeS002G036082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (837627497360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (52351718585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (837627497360 : Int) = (1 : Int) * 1099511627776 * (52351718585 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082E2LogUp - q11EdgeS002G036082E2LogDown) / q11EdgeS002G036082E2LogDown) = N3.frac (1) (837627497360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2860447497069419129915532085544357320227527464753437030684278811571512027165262705265777022679091186983148095918596991171768 : Int) * 589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 - (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * 10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195) * (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 : Int) = (-12348835741495940972617418000228155403869992066176164414417467916094494378029060501705516511542097090483302989841038744087821430204159988868072123 : Int) * 10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 * 589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) = N3.frac (-12348835741495940972617418000228155403869992066176164414417467916094494378029060501705516511542097090483302989841038744087821430204159988868072123) (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12348835741495940972617418000228155403869992066176164414417467916094494378029060501705516511542097090483302989841038744087821430204159988868072123 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040) * (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 : Int) = (-7178850252751986314937302867132970090403501899549697442716741959455705104664676412968145511686947513277149357271302570469582905069212851776591185890659619510219 : Int) * 45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogK : Rat) * L2.hi)) = N3.frac (-7178850252751986314937302867132970090403501899549697442716741959455705104664676412968145511686947513277149357271302570469582905069212851776591185890659619510219) (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2860447497069419129915532085544357320227527464753437030684278811571512027165262705265777022679091186983148095918596991171768 : Int) * 589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 + (6051451974410977607016971745738124932861340424123856316933424900828646466172175702289956383477705146954818158662176758261439298310951 : Int) * 10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195) * (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 : Int) = (-12348835740564017368558127448747541755026320826515517989102394043286746943301448945915001453389443807427736397209996747653846209431898336928185669 : Int) * 10514499547386729507196250871950989524480470331949814119652722669846341505838139826664293686611994702913136394941663184900195 * 589508286990460186378518975778444870754232803497214881621123362552409695495267696452689935766126340686497980181571091006538273420913038348779520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) = N3.frac (-12348835740564017368558127448747541755026320826515517989102394043286746943301448945915001453389443807427736397209996747653846209431898336928185669) (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (837627497360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9078427619653086870229192226988051009615185173857109176965299783307109310627122525371425010798345646572068894796194801500689410682060790571204608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12348835740564017368558127448747541755026320826515517989102394043286746943301448945915001453389443807427736397209996747653846209431898336928185669 : Int) * 837627497360 + (1 : Int) * 45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040) * (9078427619653086870229192226988051009615185173857109176965299783307109310627122525371425010798345646572068894796194801500689410682060790571204608 : Int) = (-2469767148101965210106065616430034888409542329209707867068537356923624394721646307075922961807889181448362209772318431911954413916701218133871681 : Int) * 45392138098265434351145961134940255048075925869285545884826498916535546553135612626857125053991728232860344473980974007503447053410303952856023040 * 837627497360 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogUp - q11EdgeS002G036082E2LogDown) / q11EdgeS002G036082E2LogDown)) = N3.frac (-2469767148101965210106065616430034888409542329209707867068537356923624394721646307075922961807889181448362209772318431911954413916701218133871681) (9078427619653086870229192226988051009615185173857109176965299783307109310627122525371425010798345646572068894796194801500689410682060790571204608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9078427619653086870229192226988051009615185173857109176965299783307109310627122525371425010798345646572068894796194801500689410682060790571204608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2469767148101965210106065616430034888409542329209707867068537356923624394721646307075922961807889181448362209772318431911954413916701218133871681 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 9078427619653086870229192226988051009615185173857109176965299783307109310627122525371425010798345646572068894796194801500689410682060790571204608) * (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 : Int) = (-7178850252657943067506704208163614332640156911451790797020966642910700880250758684147442692281494555313663049069757804902397498425477362292403047681619873425461 : Int) * 9078427619653086870229192226988051009615185173857109176965299783307109310627122525371425010798345646572068894796194801500689410682060790571204608 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogUp - q11EdgeS002G036082E2LogDown) / q11EdgeS002G036082E2LogDown)) + ((q11EdgeS002G036082E2LogK : Rat) * L2.lo)) = N3.frac (-7178850252657943067506704208163614332640156911451790797020966642910700880250758684147442692281494555313663049069757804902397498425477362292403047681619873425461) (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1823366596399 : Int) * 4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 ≤ (-7178850252751986314937302867132970090403501899549697442716741959455705104664676412968145511686947513277149357271302570469582905069212851776591185890659619510219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666041953589778419125443641208496518589278633455064874192654238056588387239999735554952042854650746647096680787704914193875624247338048962637397966299443757056 rfl
  have hInt115 : (-7178850252751986314937302867132970090403501899549697442716741959455705104664676412968145511686947513277149357271302570469582905069212851776591185890659619510219 : Int) * 1099511627776 < ((-1823366596399 : Int)+1) * 4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3662889673518360080243792459459481295901604799818779452286923676804665976119033145882075416670622407884415052647065098423564318437818196541362602033700556242943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogK : Rat) * L2.hi))) = N3.frac (-1823366596399) 1099511627776 := root129_rdn_cert (-1823366596399 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1823366596374 : Int)-1) * 4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 < (-7178850252657943067506704208163614332640156911451790797020966642910700880250758684147442692281494555313663049069757804902397498425477362292403047681619873425461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173326966753115547822828945590425820988758301932823419442043427529565271619116393908435355275027740460119344861566961021409955743418612918789973500290886795263 rfl
  have hInt119 : (-7178850252657943067506704208163614332640156911451790797020966642910700880250758684147442692281494555313663049069757804902397498425477362292403047681619873425461 : Int) * 1099511627776 ≤ (-1823366596374 : Int) * 4328931627108138499369236100667977814490883433273844326479577914861254363359032881437027459525273154531511733434770012617439942685156245504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4155604660355022951546407155077551993502125131341020907037534487331689091739916487528592104250245414071392388573203051596029986941737632585210026499709113204736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogUp - q11EdgeS002G036082E2LogDown) / q11EdgeS002G036082E2LogDown)) + ((q11EdgeS002G036082E2LogK : Rat) * L2.lo))) = N3.frac (-1823366596374) 1099511627776 := root129_rup_cert (-1823366596374 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082E2LogPositive.lo = N3.frac (-1823366596399) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G036082E2LogPositive.hi = N3.frac (-911683298187) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1823366596399 : Int) * 1099511627776 = (-1823366596399 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogK : Rat) * L2.hi))) = q11EdgeS002G036082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1823366596374 : Int) * 549755813888 = (-911683298187 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082E2LogY * q11EdgeS002G036082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E2LogY) * q11EdgeS002G036082E2LogP6) / ((1 : Rat) - (q11EdgeS002G036082E2LogY ^ 2))))) + ((q11EdgeS002G036082E2LogUp - q11EdgeS002G036082E2LogDown) / q11EdgeS002G036082E2LogDown)) + ((q11EdgeS002G036082E2LogK : Rat) * L2.lo))) = q11EdgeS002G036082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082E2LogValue : QI := ⟨((-1823366596399 : Rat) / 1099511627776), ((-911683298187 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082E2LogValue_exact : logI q11EdgeS002G036082E2LogArgument = q11EdgeS002G036082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082E2LogArgument q11EdgeS002G036082E2LogK q11EdgeS002G036082E2LogPositive q11EdgeS002G036082E2LogValue q11EdgeS002G036082E2LogK_exact q11EdgeS002G036082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E2LogArgument = N3.frac (4838105756282367399840322484861502199120801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (4838105756282367399840322484861502199120801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4838105756282367399840322484861502199120800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082E2LogPositive.lo = N3.frac (-1823366596399) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082E2LogPositive.hi = N3.frac (-911683298187) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G036082E2LogValue.lo = N3.frac (-1823366596399) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082E2LogValue.hi = N3.frac (-911683298187) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1823366596399 : Int) * 1099511627776 = (-1823366596399 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082E2LogPositive.lo = q11EdgeS002G036082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-911683298187 : Int) * 549755813888 = (-911683298187 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G036082E2LogPositive.hi = q11EdgeS002G036082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082E2AtanMagnitude : Rat := ((1945702831762580800849 : Rat) / 1025839288950000000000)
def q11EdgeS002G036082E2AtanReduced : Rat := ((1025839288950000000000 : Rat) / 1945702831762580800849)
def q11EdgeS002G036082E2AtanRatio : Rat := ((105975746137419199151 : Rat) / 4917244952475161601698)
def q11EdgeS002G036082E2AtanDown : Rat := ((5924128565 : Rat) / 274877906944)
def q11EdgeS002G036082E2AtanUp : Rat := ((23696514261 : Rat) / 1099511627776)
def q11EdgeS002G036082E2AtanIndex : Nat := 2
theorem q11EdgeS002G036082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082E2AtanArgument = q11EdgeS002G036082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082E2AtanArgument = N3.frac (1945702831762580800849) (1025839288950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (0 : Int) * 1025839288950000000000 ≤ (1945702831762580800849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1945702831762580800849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082E2AtanMagnitude = N3.frac (1945702831762580800849) (1025839288950000000000) := rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1945702831762580800849 : Int) * 1025839288950000000000 = (1945702831762580800849 : Int) * 1025839288950000000000 := rfl
  have hBridge11 : q11EdgeS002G036082E2AtanArgument = q11EdgeS002G036082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082E2AtanMagnitude = q11EdgeS002G036082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G036082E2AtanMagnitude = N3.frac (1945702831762580800849) (1025839288950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt5 : (1 : Int) * 1025839288950000000000 < (1945702831762580800849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919863542812580800848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1025839288950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1025839288950000000000 * (1945702831762580800849 : Int) = (1025839288950000000000 : Int) * 1 * (1945702831762580800849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082E2AtanMagnitude) = N3.frac (1025839288950000000000) (1945702831762580800849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082E2AtanReduced = N3.frac (1025839288950000000000) (1945702831762580800849) := rfl
  have hInt14 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1025839288950000000000 : Int) * 1945702831762580800849 = (1025839288950000000000 : Int) * 1945702831762580800849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082E2AtanMagnitude) = q11EdgeS002G036082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082E2AtanIndex_exact : atIdx q11EdgeS002G036082E2AtanReduced = q11EdgeS002G036082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G036082E2AtanReduced = N3.frac (1025839288950000000000) (1945702831762580800849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1945702831762580800849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1945702831762580800848 rfl
  have hInt12 : (1 : Int) * 1945702831762580800849 ≤ (1025839288950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6261011479837419199151 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G036082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1945702831762580800849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1945702831762580800848 rfl
  have hInt24 : (3 : Int) * 1945702831762580800849 ≤ (1025839288950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2369605816312257597453 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G036082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1945702831762580800849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1945702831762580800848 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1025839288950000000000 : Int) * 8 < (5 : Int) * 1945702831762580800849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521799847212904004244 rfl
  have hBridge37 : q11EdgeS002G036082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G036082E2AtanIndex]
theorem q11EdgeS002G036082E2AtanRatio_exact : (q11EdgeS002G036082E2AtanReduced - (q11EdgeS002G036082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082E2AtanReduced * ((q11EdgeS002G036082E2AtanIndex : Rat) / 4)) = q11EdgeS002G036082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G036082E2AtanReduced = N3.frac (1025839288950000000000) (1945702831762580800849) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G036082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G036082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G036082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3891405663525161601698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1025839288950000000000 : Int) * 2 - (1 : Int) * 1945702831762580800849) * (3891405663525161601698 : Int) = (105975746137419199151 : Int) * 1945702831762580800849 * 2 := rfl
  have hBridge16 : (q11EdgeS002G036082E2AtanReduced - ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (105975746137419199151) (3891405663525161601698) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1025839288950000000000 : Int) * (1 : Int) * (1945702831762580800849 : Int) = (512919644475000000000 : Int) * 1945702831762580800849 * 2 := rfl
  have hBridge22 : (q11EdgeS002G036082E2AtanReduced * ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (512919644475000000000) (1945702831762580800849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1945702831762580800849 + (512919644475000000000 : Int) * 1) * (1945702831762580800849 : Int) = (2458622476237580800849 : Int) * 1 * 1945702831762580800849 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082E2AtanReduced * ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2458622476237580800849) (1945702831762580800849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3891405663525161601698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1945702831762580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4917244952475161601698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2458622476237580800849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (105975746137419199151 : Int) * 1945702831762580800849 * (4917244952475161601698 : Int) = (105975746137419199151 : Int) * 3891405663525161601698 * (2458622476237580800849 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082E2AtanReduced - ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082E2AtanReduced * ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (105975746137419199151) (4917244952475161601698) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082E2AtanRatio = N3.frac (105975746137419199151) (4917244952475161601698) := rfl
  have hInt35 : (4917244952475161601698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4917244952475161601698 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (105975746137419199151 : Int) * 4917244952475161601698 = (105975746137419199151 : Int) * 4917244952475161601698 := rfl
  have hBridge38 : ((q11EdgeS002G036082E2AtanReduced - ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082E2AtanReduced * ((q11EdgeS002G036082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082E2AtanDown_exact : rdn q11EdgeS002G036082E2AtanRatio = q11EdgeS002G036082E2AtanDown := by
  have hBridge1 : q11EdgeS002G036082E2AtanRatio = N3.frac (105975746137419199151) (4917244952475161601698) := rfl
  have hInt2 : 0 < (4917244952475161601698 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23696514260 : Int) * 4917244952475161601698 ≤ (105975746137419199151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4089239051749230004696 rfl
  have hInt4 : (105975746137419199151 : Int) * 1099511627776 < ((23696514260 : Int)+1) * 4917244952475161601698 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828005900725931597001 rfl
  have hBridge5 : (rdn q11EdgeS002G036082E2AtanRatio) = N3.frac (23696514260) 1099511627776 := root129_rdn_cert (23696514260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23696514260 : Int) * 274877906944 = (5924128565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082E2AtanRatio) = q11EdgeS002G036082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082E2AtanUp_exact : rup q11EdgeS002G036082E2AtanRatio = q11EdgeS002G036082E2AtanUp := by
  have hBridge1 : q11EdgeS002G036082E2AtanRatio = N3.frac (105975746137419199151) (4917244952475161601698) := rfl
  have hInt2 : 0 < (4917244952475161601698 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23696514261 : Int)-1) * 4917244952475161601698 < (105975746137419199151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4089239051749230004695 rfl
  have hInt4 : (105975746137419199151 : Int) * 1099511627776 ≤ (23696514261 : Int) * 4917244952475161601698 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 828005900725931597002 rfl
  have hBridge5 : (rup q11EdgeS002G036082E2AtanRatio) = N3.frac (23696514261) 1099511627776 := root129_rup_cert (23696514261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082E2AtanUp = N3.frac (23696514261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23696514261 : Int) * 1099511627776 = (23696514261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082E2AtanRatio) = q11EdgeS002G036082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082E2AtanH0 : Rat := ((1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G036082E2AtanH1 : Rat := ((7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G036082E2AtanH2 : Rat := ((298832746884973781967910913711118338456427863984786746844137873371813133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G036082E2AtanH3 : Rat := ((564985981017837261579736076030052328687109323279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G036082E2AtanH4 : Rat := ((830820643291765716977471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G036082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082E2AtanP1 : Rat := ((35095299254648959225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G036082E2AtanP2 : Rat := ((1231680029773363792926458984375712600625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G036082E2AtanP3 : Rat := ((43226179230871142228532265563923159392927711991874334515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G036082E2AtanP4 : Rat := ((1517035695742514319396513549695975417103796785023540024643230488268400750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G036082E2AtanP5 : Rat := ((53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G036082E2AtanP6 : Rat := ((1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G036082E2AtanH6_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 6 0 = q11EdgeS002G036082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082E2AtanH5_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 5 1 = q11EdgeS002G036082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35095299254648959225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH6)) = q11EdgeS002G036082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E2AtanDown ^ 2) 5 0 q11EdgeS002G036082E2AtanH6 q11EdgeS002G036082E2AtanH5 q11EdgeS002G036082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57f69efb9c4421e2 : q11EdgeS002G036082E2AtanH4 = N3.frac (830820643291765716977471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanH4_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 4 2 = q11EdgeS002G036082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH4 = N3.frac (830820643291765716977471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_57f69efb9c4421e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35095299254648959225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-35095299254648959225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH5) = N3.frac (-35095299254648959225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-35095299254648959225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830820643291765716977471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH5)) = N3.frac (830820643291765716977471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830820643291765716977471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830820643291765716977471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH5)) = q11EdgeS002G036082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E2AtanDown ^ 2) 4 1 q11EdgeS002G036082E2AtanH5 q11EdgeS002G036082E2AtanH4 q11EdgeS002G036082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e43c047ce4d843aa : q11EdgeS002G036082E2AtanH3 = N3.frac (564985981017837261579736076030052328687109323279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanH3_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 3 3 = q11EdgeS002G036082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH3 = N3.frac (564985981017837261579736076030052328687109323279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e43c047ce4d843aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E2AtanH4 = N3.frac (830820643291765716977471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_57f69efb9c4421e2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-35095299254648959225 : Int) * (830820643291765716977471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-29157899103264474192166838849677902922619975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH4) = N3.frac (-29157899103264474192166838849677902922619975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-29157899103264474192166838849677902922619975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564985981017837261579736076030052328687109323279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH4)) = N3.frac (564985981017837261579736076030052328687109323279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564985981017837261579736076030052328687109323279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564985981017837261579736076030052328687109323279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH4)) = q11EdgeS002G036082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E2AtanDown ^ 2) 3 2 q11EdgeS002G036082E2AtanH4 q11EdgeS002G036082E2AtanH3 q11EdgeS002G036082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_73238dec68ed366d : q11EdgeS002G036082E2AtanH2 = N3.frac (298832746884973781967910913711118338456427863984786746844137873371813133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanH2_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 2 4 = q11EdgeS002G036082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH2 = N3.frac (298832746884973781967910913711118338456427863984786746844137873371813133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73238dec68ed366d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E2AtanH3 = N3.frac (564985981017837261579736076030052328687109323279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e43c047ce4d843aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35095299254648959225 : Int) * (564985981017837261579736076030052328687109323279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-19828352078502415071389914751065290572158674468624165267791414298775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH3) = N3.frac (-19828352078502415071389914751065290572158674468624165267791414298775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-19828352078502415071389914751065290572158674468624165267791414298775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298832746884973781967910913711118338456427863984786746844137873371813133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH3)) = N3.frac (298832746884973781967910913711118338456427863984786746844137873371813133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298832746884973781967910913711118338456427863984786746844137873371813133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298832746884973781967910913711118338456427863984786746844137873371813133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH3)) = q11EdgeS002G036082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E2AtanDown ^ 2) 2 3 q11EdgeS002G036082E2AtanH3 q11EdgeS002G036082E2AtanH2 q11EdgeS002G036082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f33a483b8f03a65e : q11EdgeS002G036082E2AtanH1 = N3.frac (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanH1_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 1 5 = q11EdgeS002G036082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH1 = N3.frac (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f33a483b8f03a65e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E2AtanH2 = N3.frac (298832746884973781967910913711118338456427863984786746844137873371813133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73238dec68ed366d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35095299254648959225 : Int) * (298832746884973781967910913711118338456427863984786746844137873371813133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-2097524935803384292386215258319096847313320311443614181349626276128236564259764553927300385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH2) = N3.frac (-2097524935803384292386215258319096847313320311443614181349626276128236564259764553927300385) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-2097524935803384292386215258319096847313320311443614181349626276128236564259764553927300385 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH2)) = N3.frac (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH2)) = q11EdgeS002G036082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E2AtanDown ^ 2) 1 4 q11EdgeS002G036082E2AtanH2 q11EdgeS002G036082E2AtanH1 q11EdgeS002G036082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_497a7529e85e1a5c : q11EdgeS002G036082E2AtanH0 = N3.frac (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanH0_exact : hsum (-q11EdgeS002G036082E2AtanDown ^ 2) 0 6 = q11EdgeS002G036082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge8 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (-35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E2AtanH0 = N3.frac (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_497a7529e85e1a5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E2AtanH1 = N3.frac (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f33a483b8f03a65e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-35095299254648959225 : Int) * (7526787443596457190555789049102742586398913862677856768169825474537665047361032701499909401311 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-264154857759151889262891607331485613442369035005492379759434505274784406739892745980064379170062562464639000543975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH1) = N3.frac (-264154857759151889262891607331485613442369035005492379759434505274784406739892745980064379170062562464639000543975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-264154857759151889262891607331485613442369035005492379759434505274784406739892745980064379170062562464639000543975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH1)) = N3.frac (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082E2AtanDown ^ 2)) * q11EdgeS002G036082E2AtanH1)) = q11EdgeS002G036082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E2AtanDown ^ 2) 0 5 q11EdgeS002G036082E2AtanH1 q11EdgeS002G036082E2AtanH0 q11EdgeS002G036082E2AtanH1_exact hBridge33
theorem q11EdgeS002G036082E2AtanP0_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b848d89bf986564d : q11EdgeS002G036082E2AtanP1 = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanP1_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP1 = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b848d89bf986564d
  have hBridge2 : q11EdgeS002G036082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge10 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35095299254648959225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E2AtanP0 * (q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35095299254648959225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (35095299254648959225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E2AtanP0 * (q11EdgeS002G036082E2AtanDown ^ 2)) = q11EdgeS002G036082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2AtanDown ^ 2) 0 q11EdgeS002G036082E2AtanP0 q11EdgeS002G036082E2AtanP1 q11EdgeS002G036082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1b4891c3e87b124c : q11EdgeS002G036082E2AtanP2 = N3.frac (1231680029773363792926458984375712600625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanP2_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP2 = N3.frac (1231680029773363792926458984375712600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b4891c3e87b124c
  have hBridge2 : q11EdgeS002G036082E2AtanP1 = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b848d89bf986564d
  have hBridge3 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge10 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35095299254648959225 : Int) * (35095299254648959225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1231680029773363792926458984375712600625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E2AtanP1 * (q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (1231680029773363792926458984375712600625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1231680029773363792926458984375712600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1231680029773363792926458984375712600625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E2AtanP1 * (q11EdgeS002G036082E2AtanDown ^ 2)) = q11EdgeS002G036082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2AtanDown ^ 2) 1 q11EdgeS002G036082E2AtanP1 q11EdgeS002G036082E2AtanP2 q11EdgeS002G036082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_454dcfa33bc11cdd : q11EdgeS002G036082E2AtanP3 = N3.frac (43226179230871142228532265563923159392927711991874334515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanP3_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP3 = N3.frac (43226179230871142228532265563923159392927711991874334515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_454dcfa33bc11cdd
  have hBridge2 : q11EdgeS002G036082E2AtanP2 = N3.frac (1231680029773363792926458984375712600625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b4891c3e87b124c
  have hBridge3 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge10 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1231680029773363792926458984375712600625 : Int) * (35095299254648959225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (43226179230871142228532265563923159392927711991874334515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E2AtanP2 * (q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (43226179230871142228532265563923159392927711991874334515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43226179230871142228532265563923159392927711991874334515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (43226179230871142228532265563923159392927711991874334515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E2AtanP2 * (q11EdgeS002G036082E2AtanDown ^ 2)) = q11EdgeS002G036082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2AtanDown ^ 2) 2 q11EdgeS002G036082E2AtanP2 q11EdgeS002G036082E2AtanP3 q11EdgeS002G036082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_404b57a2835c94ed : q11EdgeS002G036082E2AtanP4 = N3.frac (1517035695742514319396513549695975417103796785023540024643230488268400750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanP4_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP4 = N3.frac (1517035695742514319396513549695975417103796785023540024643230488268400750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_404b57a2835c94ed
  have hBridge2 : q11EdgeS002G036082E2AtanP3 = N3.frac (43226179230871142228532265563923159392927711991874334515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_454dcfa33bc11cdd
  have hBridge3 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge10 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43226179230871142228532265563923159392927711991874334515625 : Int) * (35095299254648959225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1517035695742514319396513549695975417103796785023540024643230488268400750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E2AtanP3 * (q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (1517035695742514319396513549695975417103796785023540024643230488268400750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1517035695742514319396513549695975417103796785023540024643230488268400750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1517035695742514319396513549695975417103796785023540024643230488268400750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E2AtanP3 * (q11EdgeS002G036082E2AtanDown ^ 2)) = q11EdgeS002G036082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2AtanDown ^ 2) 3 q11EdgeS002G036082E2AtanP3 q11EdgeS002G036082E2AtanP4 q11EdgeS002G036082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07f6bfcf7f4eedc7 : q11EdgeS002G036082E2AtanP5 = N3.frac (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanP5_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP5 = N3.frac (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_07f6bfcf7f4eedc7
  have hBridge2 : q11EdgeS002G036082E2AtanP4 = N3.frac (1517035695742514319396513549695975417103796785023540024643230488268400750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_404b57a2835c94ed
  have hBridge3 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge10 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1517035695742514319396513549695975417103796785023540024643230488268400750390625 : Int) * (35095299254648959225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E2AtanP4 * (q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E2AtanP4 * (q11EdgeS002G036082E2AtanDown ^ 2)) = q11EdgeS002G036082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2AtanDown ^ 2) 4 q11EdgeS002G036082E2AtanP4 q11EdgeS002G036082E2AtanP5 q11EdgeS002G036082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4d66842d77361d8 : q11EdgeS002G036082E2AtanP6 = N3.frac (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanP6_exact : (q11EdgeS002G036082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G036082E2AtanP6 = N3.frac (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d4d66842d77361d8
  have hBridge2 : q11EdgeS002G036082E2AtanP5 = N3.frac (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_07f6bfcf7f4eedc7
  have hBridge3 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5924128565 : Int) * (5924128565 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (35095299254648959225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E2AtanDown ^ 2) = (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanDown) := pow_two q11EdgeS002G036082E2AtanDown
  have hBridge10 : (q11EdgeS002G036082E2AtanDown ^ 2) = N3.frac (35095299254648959225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53240821722068128079007177603113021883597917342306974305467076712225012366120174714056668447265625 : Int) * (35095299254648959225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E2AtanP5 * (q11EdgeS002G036082E2AtanDown ^ 2)) = N3.frac (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E2AtanP5 * (q11EdgeS002G036082E2AtanDown ^ 2)) = q11EdgeS002G036082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E2AtanDown ^ 2) 5 q11EdgeS002G036082E2AtanP5 q11EdgeS002G036082E2AtanP6 q11EdgeS002G036082E2AtanP5_exact hBridge19
def q11EdgeS002G036082E2AtanSeries : QI := ⟨((9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935 : Rat) / (9009 * 2 ^ 494)), ((9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G036082E2AtanShifted : QI := ⟨((106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G036082E2AtanPositive : QI := ⟨((47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759 : Rat) / (859165191650390625 * 2 ^ 494)), ((238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G036082E2AtanValue : QI := ⟨((74601877655 : Rat) / 68719476736), ((596815021241 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_71978b249f04a8b8 : q11EdgeS002G036082E2AtanSeries.lo = N3.frac (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86ac46de887b5c4b : q11EdgeS002G036082E2AtanSeries.hi = N3.frac (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanSeries_exact : atser q11EdgeS002G036082E2AtanRatio = q11EdgeS002G036082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082E2AtanRatio q11EdgeS002G036082E2AtanDown q11EdgeS002G036082E2AtanUp q11EdgeS002G036082E2AtanH0 q11EdgeS002G036082E2AtanP6 q11EdgeS002G036082E2AtanSeries
    q11EdgeS002G036082E2AtanDown_exact q11EdgeS002G036082E2AtanUp_exact q11EdgeS002G036082E2AtanH0_exact q11EdgeS002G036082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E2AtanDown = N3.frac (5924128565) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082E2AtanUp = N3.frac (23696514261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082E2AtanH0 = N3.frac (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_497a7529e85e1a5c
  have hBridge7 : q11EdgeS002G036082E2AtanP6 = N3.frac (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d4d66842d77361d8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5924128565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5924128565 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (5924128565 : Int) * (1706335238523576728992573032730138787319073838117029166425751023566118039821233041860900342785532846129972435829619993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (10108549328003609326194165576045295126371385093733278297760930590286028045866774156810000477314066802504319409760881273626400045 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanH0) = N3.frac (10108549328003609326194165576045295126371385093733278297760930590286028045866774156810000477314066802504319409760881273626400045) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5924128565 : Int) * (1868502570899395693111473550990531181735873247608407362631733459217482076539019234567315424310345439563963203369140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) = N3.frac (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) / (13 : Rat)) = N3.frac (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10108549328003609326194165576045295126371385093733278297760930590286028045866774156810000477314066802504319409760881273626400045 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanH0) - ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) / (13 : Rat))) = N3.frac (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10108549328003609326194165576045295126371385093733278297760930590286028045866774156810000477314066802504319409760881273626400045 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11069249454041047766799654192664989818244692991376283991122965761216548117000320184584668720522012843538355557688030216064453125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9929145103695733801098110129192535528461632341171808014758514945633680470356092688309720494549449156963861950636401264523791544430922462187984141410185 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanH0) + ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) / (13 : Rat))) = N3.frac (9929145103695733801098110129192535528461632341171808014758514945633680470356092688309720494549449156963861950636401264523791544430922462187984141410185) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23696514261 : Int) * 274877906944 - (5924128565 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G036082E2AtanUp - q11EdgeS002G036082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((9929145103695733801098110129192535528461632341171808014758514945633680470356092688309720494549449156963861950636401264523791544430922462187984141410185 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanH0) + ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G036082E2AtanUp - q11EdgeS002G036082E2AtanDown)) = N3.frac (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082E2AtanSeries.lo = N3.frac (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71978b249f04a8b8
  have hBridge52 : q11EdgeS002G036082E2AtanSeries.hi = N3.frac (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86ac46de887b5c4b
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanH0) - ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) / (13 : Rat))) = q11EdgeS002G036082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanH0) + ((q11EdgeS002G036082E2AtanDown * q11EdgeS002G036082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G036082E2AtanUp - q11EdgeS002G036082E2AtanDown)) = q11EdgeS002G036082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7f20ccb0acde8b52 : q11EdgeS002G036082E2AtanShifted.lo = N3.frac (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f0b211a00f833a7 : q11EdgeS002G036082E2AtanShifted.hi = N3.frac (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanShifted_exact : atanS q11EdgeS002G036082E2AtanReduced = q11EdgeS002G036082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082E2AtanReduced q11EdgeS002G036082E2AtanRatio q11EdgeS002G036082E2AtanIndex q11EdgeS002G036082E2AtanSeries q11EdgeS002G036082E2AtanShifted
    q11EdgeS002G036082E2AtanIndex_exact q11EdgeS002G036082E2AtanRatio_exact q11EdgeS002G036082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G036082E2AtanSeries.lo = N3.frac (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71978b249f04a8b8
  have hBridge9 : q11EdgeS002G036082E2AtanSeries.hi = N3.frac (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86ac46de887b5c4b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (9929145103695733801082768149449234636256848020460774338870427801147632940744396257764674358859286713188027599789757754722647383627966852308518809378935 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G036082E2AtanSeries.lo) = N3.frac (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (9929145104114811565397573967717902452318466443571293135938166043558540963438868966492991015589171088220200892213163476181446072239128108656604265308041 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G036082E2AtanSeries.hi) = N3.frac (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G036082E2AtanShifted.lo = N3.frac (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f20ccb0acde8b52
  have hBridge21 : q11EdgeS002G036082E2AtanShifted.hi = N3.frac (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f0b211a00f833a7
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G036082E2AtanSeries.lo) = q11EdgeS002G036082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G036082E2AtanSeries.hi) = q11EdgeS002G036082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G036082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0a5bbbadc0bb01b6 : q11EdgeS002G036082E2AtanPositive.lo = N3.frac (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4342857c85200293 : q11EdgeS002G036082E2AtanPositive.hi = N3.frac (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E2AtanPositive_exact : atanP q11EdgeS002G036082E2AtanMagnitude = q11EdgeS002G036082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082E2AtanMagnitude q11EdgeS002G036082E2AtanReduced q11EdgeS002G036082E2AtanShifted q11EdgeS002G036082E2AtanPositive
    q11EdgeS002G036082E2AtanReduced_exact q11EdgeS002G036082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E2AtanMagnitude = N3.frac (1945702831762580800849) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (1 : Int) * 1025839288950000000000 < (1945702831762580800849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919863542812580800848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082E2AtanShifted.lo = N3.frac (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f20ccb0acde8b52
  have hBridge24 : q11EdgeS002G036082E2AtanShifted.hi = N3.frac (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4f0b211a00f833a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (21321210477221178259702023493325238704763830350476222298742658769415437789723441079297098632661343499971281153826258444612543260208738120552846829035939407444526255929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082E2AtanShifted.hi) = N3.frac (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (106606052385906059448088409029155615253153652146712082110540789424210635253557628577439723476290988004964326602235678875136461326675330641507852965461883116948124496867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082E2AtanShifted.lo) = N3.frac (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082E2AtanPositive.lo = N3.frac (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a5bbbadc0bb01b6
  have hBridge46 : q11EdgeS002G036082E2AtanPositive.hi = N3.frac (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4342857c85200293
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082E2AtanShifted.hi) = q11EdgeS002G036082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082E2AtanShifted.lo) = q11EdgeS002G036082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082E2AtanValue_exact : atanI q11EdgeS002G036082E2AtanArgument = q11EdgeS002G036082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082E2AtanArgument q11EdgeS002G036082E2AtanMagnitude q11EdgeS002G036082E2AtanPositive q11EdgeS002G036082E2AtanValue
    q11EdgeS002G036082E2AtanMagnitude_exact q11EdgeS002G036082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E2AtanArgument = N3.frac (1945702831762580800849) (1025839288950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1025839288950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025839288949999999999 rfl
  have hInt7 : (0 : Int) * 1025839288950000000000 ≤ (1945702831762580800849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1945702831762580800849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082E2AtanPositive.lo = N3.frac (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a5bbbadc0bb01b6
  have hBridge10 : q11EdgeS002G036082E2AtanPositive.hi = N3.frac (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4342857c85200293
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1193630042480 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7480320243227466096058742107830859938478369024193948189004401325424546508289430972266437636351365910653169279056664858234681695724188192152748396735428900630491561984 rfl
  have hInt13 : (47705059967352274600334375358145107915704764718967738361618936165860525618581910811650141802521369029588679288948791642393039833731675161981942530469877720210875330759 : Int) * 1099511627776 < ((1193630042480 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36463168334579993298498772647179507637285882018413434776761450314051975358940676014708308742553320289626332006057010556867022699423793311479076908864571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS002G036082E2AtanPositive.lo) = N3.frac (1193630042480) 1099511627776 := root129_rdn_cert (1193630042480 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1193630042482 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37401602673672246046183735952164956135375882134522453885925357111118611276920769013247092072198496316178474622619558195058033256803685723797661767446193429902197260287 rfl
  have hInt17 : (238525299836961204853192172442641304334053261069382980380661291528234366362113277168283391746303327317509844271112188714898441675154577656543636441945902058919679069213 : Int) * 1099511627776 ≤ (1193630042482 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182315840215365050926603837822886881743445373078514460942903901086263998059229765921626639822324934685219031802948818880450488718936221794361464760553806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS002G036082E2AtanPositive.hi) = N3.frac (1193630042482) 1099511627776 := root129_rup_cert (1193630042482 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082E2AtanValue.lo = N3.frac (74601877655) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G036082E2AtanValue.hi = N3.frac (596815021241) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193630042480 : Int) * 68719476736 = (74601877655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082E2AtanPositive.lo) = q11EdgeS002G036082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1193630042482 : Int) * 549755813888 = (596815021241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082E2AtanPositive.hi) = q11EdgeS002G036082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082E2 : EV := ⟨⟨((-533460977481 : Rat) / 1099511627776), ((-266730488737 : Rat) / 549755813888)⟩, ⟨((-1823366596399 : Rat) / 2199023255552), ((-911683298187 : Rat) / 1099511627776)⟩, ⟨((74601877655 : Rat) / 68719476736), ((596815021241 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082E2AtU_exact : edge q11EdgeS002G036082E2U q11EdgeS002G036082Y = q11EdgeS002G036082E2 := by
  refine q11Edge082_exact q11EdgeS002G036082E2U q11EdgeS002G036082Y q11EdgeS002G036082E2LogArgument q11EdgeS002G036082E2AtanArgument q11EdgeS002G036082E2LogValue q11EdgeS002G036082E2AtanValue q11EdgeS002G036082E2
    q11EdgeS002G036082E2LogArgument_exact q11EdgeS002G036082E2AtanArgument_exact q11EdgeS002G036082E2LogValue_exact q11EdgeS002G036082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E2U = N3.frac (1945702831762580800849) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (1945702831762580800849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1945702831762580800849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082E2LogValue.lo = N3.frac (-1823366596399) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082E2LogValue.hi = N3.frac (-911683298187) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1823366596399 : Int) * (2199023255552 : Int) = (-1823366596399 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) = N3.frac (-1823366596399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-911683298187 : Int) * (1099511627776 : Int) = (-911683298187 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) = N3.frac (-911683298187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082E2AtanValue.lo = N3.frac (74601877655) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G036082E2AtanValue.hi = N3.frac (596815021241) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1823366596399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4022389851951 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4022389851951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1945702831762580800849 : Int) * (-4022389851951 : Int) * (11083372942183015634351958261760000 : Int) = (-7826375325394128847908684125106399 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7826375325394128847908684125106399) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541180319442530060271091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (74601877655 : Int) * (541180319442530060271091712 : Int) = (119577401762406395956640625 : Int) * 1008026896868888401 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.lo) = N3.frac (119577401762406395956640625) (541180319442530060271091712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541180319442530060271091712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7826375325394128847908684125106399 : Int) * 541180319442530060271091712 + (119577401762406395956640625 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (-5377430137300045858716684125106399 : Int) * 11083372942183015634351958261760000 * 541180319442530060271091712 := rfl
  have hBridge57 : ((q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.lo)) = N3.frac (-5377430137300045858716684125106399) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-911683298187 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2011194925963 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2011194925963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1945702831762580800849 : Int) * (-2011194925963 : Int) * (5541686471091507817175979130880000 : Int) = (-3913187662672743138557309802542587 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3913187662672743138557309802542587) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (596815021241 : Int) * (4329442555540240482168733696 : Int) = (956619214100854041542109375 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.hi) = N3.frac (956619214100854041542109375) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3913187662672743138557309802542587 : Int) * 4329442555540240482168733696 + (956619214100854041542109375 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-2688715068623649965383409802542587 : Int) * 5541686471091507817175979130880000 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.hi)) = N3.frac (-2688715068623649965383409802542587) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-533460977481 : Int) * 11083372942183015634351958261760000 ≤ (-5377430137300045858716684125106399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8925822460671855500048069742821376 rfl
  have hInt80 : (-5377430137300045858716684125106399 : Int) * 1099511627776 < ((-533460977481 : Int)+1) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157550481511160134303888518938623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.lo))) = N3.frac (-533460977481) 1099511627776 := root129_rdn_cert (-533460977481 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-533460977474 : Int)-1) * 5541686471091507817175979130880000 < (-2688715068623649965383409802542587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210172953142457310571180995903487 rfl
  have hInt84 : (-2688715068623649965383409802542587 : Int) * 1099511627776 ≤ (-533460977474 : Int) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5331513517949050506604798134976512 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.hi))) = N3.frac (-533460977474) 1099511627776 := root129_rup_cert (-533460977474 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082E2.g.lo = N3.frac (-533460977481) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-533460977481 : Int) * 1099511627776 = (-533460977481 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.lo))) = q11EdgeS002G036082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082E2.g.hi = N3.frac (-266730488737) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-533460977474 : Int) * 549755813888 = (-266730488737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E2AtanValue.hi))) = q11EdgeS002G036082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082E2.l.lo = N3.frac (-1823366596399) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1823366596399 : Int) * 2199023255552 = (-1823366596399 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.lo) = q11EdgeS002G036082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082E2.l.hi = N3.frac (-911683298187) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-911683298187 : Int) * 1099511627776 = (-911683298187 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E2LogValue.hi) = q11EdgeS002G036082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082E2.a.lo = N3.frac (74601877655) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (74601877655 : Int) * 68719476736 = (74601877655 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G036082E2AtanValue.lo = q11EdgeS002G036082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082E2.a.hi = N3.frac (596815021241) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (596815021241 : Int) * 549755813888 = (596815021241 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082E2AtanValue.hi = q11EdgeS002G036082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082E2_exact : edge (q11EdgeS002G036082X - 2) q11EdgeS002G036082Y = q11EdgeS002G036082E2 := by
  rw [q11EdgeS002G036082E2U_exact]
  exact q11EdgeS002G036082E2AtU_exact

end Li2Lean.P0.Q11Data
end
