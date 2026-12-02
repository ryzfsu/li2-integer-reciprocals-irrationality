/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082E2U : Rat := ((122150282290979897081 : Rat) / 314755472843930845000)
def q11EdgeS002G030082E2LogArgument : Rat := ((18616918070284122136875804189269352320561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082E2AtanArgument : Rat := ((122150282290979897081 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082E2U_exact : q11EdgeS002G030082X - 2 = q11EdgeS002G030082E2U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 1 - (2 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (122150282290979897081 : Int) * 314755472843930845000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082X - (2 : Rat)) = N3.frac (122150282290979897081) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082E2U = N3.frac (122150282290979897081) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122150282290979897081 : Int) * 314755472843930845000 = (122150282290979897081 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X - (2 : Rat)) = q11EdgeS002G030082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082E2LogArgument_exact : q11EdgeS002G030082E2U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082E2LogArgument := by
  have hBridge1 : q11EdgeS002G030082E2U = N3.frac (122150282290979897081) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122150282290979897081 : Int) * (122150282290979897081 : Int) * (99071007685206487618886951142414025000000 : Int) = (14920691463766077054219554189269352320561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082E2U * q11EdgeS002G030082E2U) = N3.frac (14920691463766077054219554189269352320561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2U ^ 2) = (q11EdgeS002G030082E2U * q11EdgeS002G030082E2U) := pow_two q11EdgeS002G030082E2U
  have hBridge8 : (q11EdgeS002G030082E2U ^ 2) = N3.frac (14920691463766077054219554189269352320561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14920691463766077054219554189269352320561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (18616918070284122136875804189269352320561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082E2U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (18616918070284122136875804189269352320561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082E2LogArgument = N3.frac (18616918070284122136875804189269352320561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18616918070284122136875804189269352320561 : Int) * 99071007685206487618886951142414025000000 = (18616918070284122136875804189269352320561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082E2U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082E2AtanArgument_exact : q11EdgeS002G030082E2U / q11EdgeS002G030082Y = q11EdgeS002G030082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G030082E2U = N3.frac (122150282290979897081) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (122150282290979897081 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (122150282290979897081 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082E2U / q11EdgeS002G030082Y) = N3.frac (122150282290979897081) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082E2AtanArgument = N3.frac (122150282290979897081) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122150282290979897081 : Int) * 60796600287500000000 = (122150282290979897081 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082E2U / q11EdgeS002G030082Y) = q11EdgeS002G030082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082E2LogK : Int := -2
def q11EdgeS002G030082E2LogDown : Rat := ((826458451161 : Rat) / 1099511627776)
def q11EdgeS002G030082E2LogUp : Rat := ((413229225581 : Rat) / 549755813888)
def q11EdgeS002G030082E2LogY : Rat := ((-273053176615 : Rat) / 1925970078937)
theorem q11EdgeS002G030082E2LogK_exact : logRed q11EdgeS002G030082E2LogArgument = q11EdgeS002G030082E2LogK := by
  have hBridge1 : q11EdgeS002G030082E2LogArgument = N3.frac (18616918070284122136875804189269352320561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-43337807676259675341950368691665216862959 : Int) * 18616918070284122136875804189269352320561 + (8143819606824614812043462415744887572215 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082E2LogArgument.num = (18616918070284122136875804189269352320561 : Int) ∧ q11EdgeS002G030082E2LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (-43337807676259675341950368691665216862959) (8143819606824614812043462415744887572215) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18616918070284122136875804189269352320561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18616918070284122136875804189269352320561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18616918070284122136875804189269352320561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12383875960650810952360868892801753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616918070284122136875804189269352320561 : Int) * 8 * (12383875960650810952360868892801753125000 : Int) = (18616918070284122136875804189269352320561 : Int) * 99071007685206487618886951142414025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G030082E2LogArgument / pow2z (-3 : Int)) = N3.frac (18616918070284122136875804189269352320561) (12383875960650810952360868892801753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (12383875960650810952360868892801753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12383875960650810952360868892801753124999 rfl
  have hInt42 : (4 : Int) * 12383875960650810952360868892801753125000 < (18616918070284122136875804189269352320561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6315250368249122601183936996601044461682 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G030082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18616918070284122136875804189269352320561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G030082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G030082E2LogDown_exact : rdn (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK) = q11EdgeS002G030082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G030082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G030082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G030082E2LogArgument = N3.frac (18616918070284122136875804189269352320561) (99071007685206487618886951142414025000000) := rfl
  have hInt11 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18616918070284122136875804189269352320561 : Int) * 4 * (24767751921301621904721737785603506250000 : Int) = (18616918070284122136875804189269352320561 : Int) * 99071007685206487618886951142414025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK) = N3.frac (18616918070284122136875804189269352320561) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24767751921301621904721737785603506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (826458451161 : Int) * 24767751921301621904721737785603506250000 ≤ (18616918070284122136875804189269352320561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11703503029952816314341903063284807252336 rfl
  have hInt19 : (18616918070284122136875804189269352320561 : Int) * 1099511627776 < ((826458451161 : Int)+1) * 24767751921301621904721737785603506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13064248891348805590379834722318698997663 rfl
  have hBridge20 : (rdn (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK)) = N3.frac (826458451161) 1099511627776 := root129_rdn_cert (826458451161 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G030082E2LogDown = N3.frac (826458451161) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (826458451161 : Int) * 1099511627776 = (826458451161 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK)) = q11EdgeS002G030082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G030082E2LogUp_exact : rup (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK) = q11EdgeS002G030082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G030082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G030082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G030082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G030082E2LogArgument = N3.frac (18616918070284122136875804189269352320561) (99071007685206487618886951142414025000000) := rfl
  have hInt18 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24767751921301621904721737785603506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616918070284122136875804189269352320561 : Int) * 4 * (24767751921301621904721737785603506250000 : Int) = (18616918070284122136875804189269352320561 : Int) * 99071007685206487618886951142414025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK) = N3.frac (18616918070284122136875804189269352320561) (24767751921301621904721737785603506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24767751921301621904721737785603506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((826458451162 : Int)-1) * 24767751921301621904721737785603506250000 < (18616918070284122136875804189269352320561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11703503029952816314341903063284807252335 rfl
  have hInt26 : (18616918070284122136875804189269352320561 : Int) * 1099511627776 ≤ (826458451162 : Int) * 24767751921301621904721737785603506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13064248891348805590379834722318698997664 rfl
  have hBridge27 : (rup (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK)) = N3.frac (826458451162) 1099511627776 := root129_rup_cert (826458451162 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G030082E2LogUp = N3.frac (413229225581) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (826458451162 : Int) * 549755813888 = (413229225581 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G030082E2LogArgument / pow2z q11EdgeS002G030082E2LogK)) = q11EdgeS002G030082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G030082E2LogY_exact : logCoordinate q11EdgeS002G030082E2LogDown = q11EdgeS002G030082E2LogY := by
  have hBridge1 : q11EdgeS002G030082E2LogDown = N3.frac (826458451161) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826458451161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273053176615 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082E2LogDown - (1 : Rat)) = N3.frac (-273053176615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826458451161 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925970078937 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082E2LogDown + (1 : Rat)) = N3.frac (1925970078937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273053176615 : Int) * 1099511627776 * (1925970078937 : Int) = (-273053176615 : Int) * 1099511627776 * (1925970078937 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082E2LogDown - (1 : Rat)) / (q11EdgeS002G030082E2LogDown + (1 : Rat))) = N3.frac (-273053176615) (1925970078937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082E2LogDown = ((q11EdgeS002G030082E2LogDown - (1 : Rat)) / (q11EdgeS002G030082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082E2LogDown = N3.frac (-273053176615) (1925970078937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt23 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273053176615 : Int) * 1925970078937 = (-273053176615 : Int) * 1925970078937 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082E2LogDown = q11EdgeS002G030082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082E2LogH0 : Rat := ((489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332 : Rat) / 486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357)
def q11EdgeS002G030082E2LogH1 : Rat := ((44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591 : Rat) / 131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053)
def q11EdgeS002G030082E2LogH2 : Rat := ((35885499752171468772702371827286934786385744272082386891937049049111667983712 : Rat) / 176848122656607898395389057547131870927343018921016493580702310834702421524185)
def q11EdgeS002G030082E2LogH3 : Rat := ((1383821891807819289471553762344250369102598893351439 : Rat) / 9535234495424446786784675934056565395934753726365973)
def q11EdgeS002G030082E2LogH4 : Rat := ((41473990529902415567273684 : Rat) / 367226713751098807093946931)
def q11EdgeS002G030082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082E2LogP1 : Rat := ((74558037259542382858225 : Rat) / 3709360744960594011049969)
def q11EdgeS002G030082E2LogP2 : Rat := ((5558900919995310235785659108375446320450150625 : Rat) / 13759357136254612967943255316098939965273814900961)
def q11EdgeS002G030082E2LogP3 : Rat := ((414460741915114771234547885359410270186542963562607948839619270140625 : Rat) / 51038419237116276593185875193977451927083122343727703775094462001357120209)
def q11EdgeS002G030082E2LogP4 : Rat := ((30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625 : Rat) / 189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521)
def q11EdgeS002G030082E2LogP5 : Rat := ((2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625 : Rat) / 702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849)
def q11EdgeS002G030082E2LogP6 : Rat := ((171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625 : Rat) / 2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681)
theorem q11EdgeS002G030082E2LogH6_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 6 0 = q11EdgeS002G030082E2LogH6 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082E2LogH5_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 5 1 = q11EdgeS002G030082E2LogH5 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74558037259542382858225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3709360744960594011049969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH6)) = q11EdgeS002G030082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 5 0 q11EdgeS002G030082E2LogH6 q11EdgeS002G030082E2LogH5 q11EdgeS002G030082E2LogH6_exact hBridge32
theorem q11EdgeS002G030082E2LogH4_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 4 2 = q11EdgeS002G030082E2LogH4 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH4 = N3.frac (41473990529902415567273684) (367226713751098807093946931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40802968194566534121549659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74558037259542382858225 : Int) * (1 : Int) * (40802968194566534121549659 : Int) = (74558037259542382858225 : Int) * 3709360744960594011049969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH5) = N3.frac (74558037259542382858225) (40802968194566534121549659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40802968194566534121549659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367226713751098807093946931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40802968194566534121549659 + (74558037259542382858225 : Int) * 9) * (367226713751098807093946931 : Int) = (41473990529902415567273684 : Int) * 9 * 40802968194566534121549659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH5)) = N3.frac (41473990529902415567273684) (367226713751098807093946931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367226713751098807093946931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367226713751098807093946931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41473990529902415567273684 : Int) * 367226713751098807093946931 = (41473990529902415567273684 : Int) * 367226713751098807093946931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH5)) = q11EdgeS002G030082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 4 1 q11EdgeS002G030082E2LogH5 q11EdgeS002G030082E2LogH4 q11EdgeS002G030082E2LogH5_exact hBridge32
theorem q11EdgeS002G030082E2LogH3_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 3 3 = q11EdgeS002G030082E2LogH3 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH3 = N3.frac (1383821891807819289471553762344250369102598893351439) (9535234495424446786784675934056565395934753726365973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E2LogH4 = N3.frac (41473990529902415567273684) (367226713751098807093946931) := rfl
  have hInt19 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367226713751098807093946931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1362176356489206683826382276293795056562107675195139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74558037259542382858225 : Int) * (41473990529902415567273684 : Int) * (1362176356489206683826382276293795056562107675195139 : Int) = (3092219331230372235024498007207901791498745450900 : Int) * 3709360744960594011049969 * 367226713751098807093946931 := rfl
  have hBridge23 : ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH4) = N3.frac (3092219331230372235024498007207901791498745450900) (1362176356489206683826382276293795056562107675195139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1362176356489206683826382276293795056562107675195139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9535234495424446786784675934056565395934753726365973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1362176356489206683826382276293795056562107675195139 + (3092219331230372235024498007207901791498745450900 : Int) * 7) * (9535234495424446786784675934056565395934753726365973 : Int) = (1383821891807819289471553762344250369102598893351439 : Int) * 7 * 1362176356489206683826382276293795056562107675195139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH4)) = N3.frac (1383821891807819289471553762344250369102598893351439) (9535234495424446786784675934056565395934753726365973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9535234495424446786784675934056565395934753726365973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9535234495424446786784675934056565395934753726365973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1383821891807819289471553762344250369102598893351439 : Int) * 9535234495424446786784675934056565395934753726365973 = (1383821891807819289471553762344250369102598893351439 : Int) * 9535234495424446786784675934056565395934753726365973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH4)) = q11EdgeS002G030082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 3 2 q11EdgeS002G030082E2LogH4 q11EdgeS002G030082E2LogH3 q11EdgeS002G030082E2LogH4_exact hBridge32
theorem q11EdgeS002G030082E2LogH2_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 2 4 = q11EdgeS002G030082E2LogH2 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH2 = N3.frac (35885499752171468772702371827286934786385744272082386891937049049111667983712) (176848122656607898395389057547131870927343018921016493580702310834702421524185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E2LogH3 = N3.frac (1383821891807819289471553762344250369102598893351439) (9535234495424446786784675934056565395934753726365973) := rfl
  have hInt19 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9535234495424446786784675934056565395934753726365973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35369624531321579679077811509426374185468603784203298716140462166940484304837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74558037259542382858225 : Int) * (1383821891807819289471553762344250369102598893351439 : Int) * (35369624531321579679077811509426374185468603784203298716140462166940484304837 : Int) = (103175044169977818724912063572112120183428097575817635159317376434236735775 : Int) * 3709360744960594011049969 * 9535234495424446786784675934056565395934753726365973 := rfl
  have hBridge23 : ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH3) = N3.frac (103175044169977818724912063572112120183428097575817635159317376434236735775) (35369624531321579679077811509426374185468603784203298716140462166940484304837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35369624531321579679077811509426374185468603784203298716140462166940484304837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176848122656607898395389057547131870927343018921016493580702310834702421524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35369624531321579679077811509426374185468603784203298716140462166940484304837 + (103175044169977818724912063572112120183428097575817635159317376434236735775 : Int) * 5) * (176848122656607898395389057547131870927343018921016493580702310834702421524185 : Int) = (35885499752171468772702371827286934786385744272082386891937049049111667983712 : Int) * 5 * 35369624531321579679077811509426374185468603784203298716140462166940484304837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH3)) = N3.frac (35885499752171468772702371827286934786385744272082386891937049049111667983712) (176848122656607898395389057547131870927343018921016493580702310834702421524185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176848122656607898395389057547131870927343018921016493580702310834702421524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176848122656607898395389057547131870927343018921016493580702310834702421524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35885499752171468772702371827286934786385744272082386891937049049111667983712 : Int) * 176848122656607898395389057547131870927343018921016493580702310834702421524185 = (35885499752171468772702371827286934786385744272082386891937049049111667983712 : Int) * 176848122656607898395389057547131870927343018921016493580702310834702421524185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH3)) = q11EdgeS002G030082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 2 3 q11EdgeS002G030082E2LogH3 q11EdgeS002G030082E2LogH2 q11EdgeS002G030082E2LogH3_exact hBridge32
theorem q11EdgeS002G030082E2LogH1_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 1 5 = q11EdgeS002G030082E2LogH1 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH1 = N3.frac (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591) (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E2LogH2 = N3.frac (35885499752171468772702371827286934786385744272082386891937049049111667983712) (176848122656607898395389057547131870927343018921016493580702310834702421524185) := rfl
  have hInt19 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176848122656607898395389057547131870927343018921016493580702310834702421524185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74558037259542382858225 : Int) * (35885499752171468772702371827286934786385744272082386891937049049111667983712 : Int) * (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) = (535110485519939862967262746239953168395234426224200703040476335352261470650253181200722187461046240 : Int) * 3709360744960594011049969 * 176848122656607898395389057547131870927343018921016493580702310834702421524185 := rfl
  have hBridge23 : ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH2) = N3.frac (535110485519939862967262746239953168395234426224200703040476335352261470650253181200722187461046240) (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 + (535110485519939862967262746239953168395234426224200703040476335352261470650253181200722187461046240 : Int) * 3) * (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) = (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591 : Int) * 3 * 131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH2)) = N3.frac (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591) (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591 : Int) * 131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 = (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591 : Int) * 131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH2)) = q11EdgeS002G030082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 1 4 q11EdgeS002G030082E2LogH2 q11EdgeS002G030082E2LogH1 q11EdgeS002G030082E2LogH2_exact hBridge32
theorem q11EdgeS002G030082E2LogH0_exact : hsum (q11EdgeS002G030082E2LogY ^ 2) 0 6 = q11EdgeS002G030082E2LogH0 := by
  have hBridge1 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt2 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge6 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge8 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E2LogH0 = N3.frac (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332) (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E2LogH1 = N3.frac (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591) (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053) := rfl
  have hInt19 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74558037259542382858225 : Int) * (44268009419013111729471572165401497873647867217202278732463254791261454367514396944338645384606179591 : Int) * (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) = (3300535895668552736812086959087894253437801775097457533603140092402178332572137499968039339902563523703450785171564241485975 : Int) * 3709360744960594011049969 * 131198696800479515599512928257484634115757898372934234088268335367727578690592431289413769591435400053 := rfl
  have hBridge23 : ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH1) = N3.frac (3300535895668552736812086959087894253437801775097457533603140092402178332572137499968039339902563523703450785171564241485975) (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 + (3300535895668552736812086959087894253437801775097457533603140092402178332572137499968039339902563523703450785171564241485975 : Int) * 1) * (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) = (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332 : Int) * 1 * 486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH1)) = N3.frac (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332) (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332 : Int) * 486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 = (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332 : Int) * 486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082E2LogY ^ 2) * q11EdgeS002G030082E2LogH1)) = q11EdgeS002G030082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 0 5 q11EdgeS002G030082E2LogH1 q11EdgeS002G030082E2LogH0 q11EdgeS002G030082E2LogH1_exact hBridge32
theorem q11EdgeS002G030082E2LogP0_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082E2LogP0 := by
  have hBridge1 : q11EdgeS002G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082E2LogP1_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082E2LogP1 := by
  have hBridge1 : q11EdgeS002G030082E2LogP1 = N3.frac (74558037259542382858225) (3709360744960594011049969) := rfl
  have hBridge2 : q11EdgeS002G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt4 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge8 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge10 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74558037259542382858225 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1 * 3709360744960594011049969 := rfl
  have hBridge15 : (q11EdgeS002G030082E2LogP0 * (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74558037259542382858225 : Int) * 3709360744960594011049969 = (74558037259542382858225 : Int) * 3709360744960594011049969 := rfl
  have hBridge19 : (q11EdgeS002G030082E2LogP0 * (q11EdgeS002G030082E2LogY ^ 2)) = q11EdgeS002G030082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 0 q11EdgeS002G030082E2LogP0 q11EdgeS002G030082E2LogP1 q11EdgeS002G030082E2LogP0_exact hBridge19
theorem q11EdgeS002G030082E2LogP2_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082E2LogP2 := by
  have hBridge1 : q11EdgeS002G030082E2LogP2 = N3.frac (5558900919995310235785659108375446320450150625) (13759357136254612967943255316098939965273814900961) := rfl
  have hBridge2 : q11EdgeS002G030082E2LogP1 = N3.frac (74558037259542382858225) (3709360744960594011049969) := rfl
  have hBridge3 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt4 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge8 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge10 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge9.trans hBridge8
  have hInt11 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13759357136254612967943255316098939965273814900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74558037259542382858225 : Int) * (74558037259542382858225 : Int) * (13759357136254612967943255316098939965273814900961 : Int) = (5558900919995310235785659108375446320450150625 : Int) * 3709360744960594011049969 * 3709360744960594011049969 := rfl
  have hBridge15 : (q11EdgeS002G030082E2LogP1 * (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (5558900919995310235785659108375446320450150625) (13759357136254612967943255316098939965273814900961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13759357136254612967943255316098939965273814900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13759357136254612967943255316098939965273814900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5558900919995310235785659108375446320450150625 : Int) * 13759357136254612967943255316098939965273814900961 = (5558900919995310235785659108375446320450150625 : Int) * 13759357136254612967943255316098939965273814900961 := rfl
  have hBridge19 : (q11EdgeS002G030082E2LogP1 * (q11EdgeS002G030082E2LogY ^ 2)) = q11EdgeS002G030082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 1 q11EdgeS002G030082E2LogP1 q11EdgeS002G030082E2LogP2 q11EdgeS002G030082E2LogP1_exact hBridge19
theorem q11EdgeS002G030082E2LogP3_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082E2LogP3 := by
  have hBridge1 : q11EdgeS002G030082E2LogP3 = N3.frac (414460741915114771234547885359410270186542963562607948839619270140625) (51038419237116276593185875193977451927083122343727703775094462001357120209) := rfl
  have hBridge2 : q11EdgeS002G030082E2LogP2 = N3.frac (5558900919995310235785659108375446320450150625) (13759357136254612967943255316098939965273814900961) := rfl
  have hBridge3 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt4 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge8 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge10 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge9.trans hBridge8
  have hInt11 : (13759357136254612967943255316098939965273814900961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51038419237116276593185875193977451927083122343727703775094462001357120209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5558900919995310235785659108375446320450150625 : Int) * (74558037259542382858225 : Int) * (51038419237116276593185875193977451927083122343727703775094462001357120209 : Int) = (414460741915114771234547885359410270186542963562607948839619270140625 : Int) * 13759357136254612967943255316098939965273814900961 * 3709360744960594011049969 := rfl
  have hBridge15 : (q11EdgeS002G030082E2LogP2 * (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (414460741915114771234547885359410270186542963562607948839619270140625) (51038419237116276593185875193977451927083122343727703775094462001357120209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51038419237116276593185875193977451927083122343727703775094462001357120209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51038419237116276593185875193977451927083122343727703775094462001357120209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (414460741915114771234547885359410270186542963562607948839619270140625 : Int) * 51038419237116276593185875193977451927083122343727703775094462001357120209 = (414460741915114771234547885359410270186542963562607948839619270140625 : Int) * 51038419237116276593185875193977451927083122343727703775094462001357120209 := rfl
  have hBridge19 : (q11EdgeS002G030082E2LogP2 * (q11EdgeS002G030082E2LogY ^ 2)) = q11EdgeS002G030082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 2 q11EdgeS002G030082E2LogP2 q11EdgeS002G030082E2LogP3 q11EdgeS002G030082E2LogP2_exact hBridge19
theorem q11EdgeS002G030082E2LogP4_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082E2LogP4 := by
  have hBridge1 : q11EdgeS002G030082E2LogP4 = N3.frac (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625) (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521) := rfl
  have hBridge2 : q11EdgeS002G030082E2LogP3 = N3.frac (414460741915114771234547885359410270186542963562607948839619270140625) (51038419237116276593185875193977451927083122343727703775094462001357120209) := rfl
  have hBridge3 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt4 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge8 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge10 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge9.trans hBridge8
  have hInt11 : (51038419237116276593185875193977451927083122343727703775094462001357120209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (414460741915114771234547885359410270186542963562607948839619270140625 : Int) * (74558037259542382858225 : Int) * (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 : Int) = (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625 : Int) * 51038419237116276593185875193977451927083122343727703775094462001357120209 * 3709360744960594011049969 := rfl
  have hBridge15 : (q11EdgeS002G030082E2LogP3 * (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625) (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625 : Int) * 189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 = (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625 : Int) * 189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 := rfl
  have hBridge19 : (q11EdgeS002G030082E2LogP3 * (q11EdgeS002G030082E2LogY ^ 2)) = q11EdgeS002G030082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 3 q11EdgeS002G030082E2LogP3 q11EdgeS002G030082E2LogP4 q11EdgeS002G030082E2LogP3_exact hBridge19
theorem q11EdgeS002G030082E2LogP5_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082E2LogP5 := by
  have hBridge1 : q11EdgeS002G030082E2LogP5 = N3.frac (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625) (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849) := rfl
  have hBridge2 : q11EdgeS002G030082E2LogP4 = N3.frac (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625) (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521) := rfl
  have hBridge3 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt4 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge8 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge10 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge9.trans hBridge8
  have hInt11 : (189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30901379438324706530788656674597682624762393731449399505302748686545842191406535585187890625 : Int) * (74558037259542382858225 : Int) * (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 : Int) = (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625 : Int) * 189319908803000744010841166316716643745682393034537134326505534441165337215862094212718282238723521 * 3709360744960594011049969 := rfl
  have hBridge15 : (q11EdgeS002G030082E2LogP4 * (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625) (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625 : Int) * 702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 = (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625 : Int) * 702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 := rfl
  have hBridge19 : (q11EdgeS002G030082E2LogP4 * (q11EdgeS002G030082E2LogY ^ 2)) = q11EdgeS002G030082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 4 q11EdgeS002G030082E2LogP4 q11EdgeS002G030082E2LogP5 q11EdgeS002G030082E2LogP4_exact hBridge19
theorem q11EdgeS002G030082E2LogP6_exact : (q11EdgeS002G030082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082E2LogP6 := by
  have hBridge1 : q11EdgeS002G030082E2LogP6 = N3.frac (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625) (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681) := rfl
  have hBridge2 : q11EdgeS002G030082E2LogP5 = N3.frac (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625) (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849) := rfl
  have hBridge3 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hInt4 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge8 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge10 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge9.trans hBridge8
  have hInt11 : (702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2303946199533870340565635094433016535542667982705412415663094853022244219994980288266812992038006177965846181640625 : Int) * (74558037259542382858225 : Int) * (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 : Int) = (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625 : Int) * 702255837953370559805296152802739076895238047620094210109446999043485200489739916231129914305427820401300430402619506620849 * 3709360744960594011049969 := rfl
  have hBridge15 : (q11EdgeS002G030082E2LogP5 * (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625) (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625 : Int) * 2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 = (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625 : Int) * 2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 := rfl
  have hBridge19 : (q11EdgeS002G030082E2LogP5 * (q11EdgeS002G030082E2LogY ^ 2)) = q11EdgeS002G030082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2LogY ^ 2) 5 q11EdgeS002G030082E2LogP5 q11EdgeS002G030082E2LogP6 q11EdgeS002G030082E2LogP5_exact hBridge19
def q11EdgeS002G030082E2LogPositive : QI := ⟨((-229765783429 : Rat) / 137438953472), ((-459531566847 : Rat) / 274877906944)⟩
theorem q11EdgeS002G030082E2LogPositive_exact : logPos q11EdgeS002G030082E2LogArgument q11EdgeS002G030082E2LogK = q11EdgeS002G030082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082E2LogArgument q11EdgeS002G030082E2LogK q11EdgeS002G030082E2LogDown q11EdgeS002G030082E2LogUp q11EdgeS002G030082E2LogY q11EdgeS002G030082E2LogH0 q11EdgeS002G030082E2LogP6 q11EdgeS002G030082E2LogPositive
    q11EdgeS002G030082E2LogDown_exact q11EdgeS002G030082E2LogUp_exact q11EdgeS002G030082E2LogY_exact q11EdgeS002G030082E2LogH0_exact q11EdgeS002G030082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E2LogDown = N3.frac (826458451161) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082E2LogUp = N3.frac (413229225581) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G030082E2LogY = N3.frac (-273053176615) (1925970078937) := rfl
  have hBridge7 : q11EdgeS002G030082E2LogH0 = N3.frac (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332) (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357) := rfl
  have hBridge8 : q11EdgeS002G030082E2LogP6 = N3.frac (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625) (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826458451161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826458451160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925970078937 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925970078936 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273053176615 : Int) * 1 < (0 : Int) * 1925970078937 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273053176614 rfl
  have hBridge16 : q11EdgeS002G030082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082E2LogY) = N3.frac (273053176615) (1925970078937) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273053176615) (1925970078937))
  have hInt18 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273053176615 : Int) * (489963831597354350681882320851386074541837768775822745139449910429537422271961899448141069953564043061804649054186882329734332 : Int) * (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) = (-133786180644114515083478659036079618979423983484222260370496349196462412276377847092564134607465592498868410198820983485997171221625046180 : Int) * 1925970078937 * 486663295701685797945070233892298180288399967000725287605846770337135243939389761948173030613661479538101198269015318088248357 := rfl
  have hBridge22 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0) = N3.frac (-133786180644114515083478659036079618979423983484222260370496349196462412276377847092564134607465592498868410198820983485997171221625046180) (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-133786180644114515083478659036079618979423983484222260370496349196462412276377847092564134607465592498868410198820983485997171221625046180 : Int) * (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) = (-267572361288229030166957318072159237958847966968444520740992698392924824552755694185128269214931184997736820397641966971994342443250092360 : Int) * 1 * 937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) = N3.frac (-267572361288229030166957318072159237958847966968444520740992698392924824552755694185128269214931184997736820397641966971994342443250092360) (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5016998436836174333935112401084781496206390514709328442972531811624130097958428970880218918871090206056441157053419424587570917009997034306191893526430059967097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273053176615 : Int) * (171777706588827374209267447263747373662484284533172826069872177697068364455214624225112466697457623422882882398859924166475819707275390625 : Int) * (5016998436836174333935112401084781496206390514709328442972531811624130097958428970880218918871090206056441157053419424587570917009997034306191893526430059967097 : Int) = (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * 1925970078937 * 2604920238223640809189955111480082691476556279497814300458244093288948481029664389290384077351174884440956662843981645442136570530206891261676203681 := rfl
  have hBridge32 : ((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) = N3.frac (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375) (5016998436836174333935112401084781496206390514709328442972531811624130097958428970880218918871090206056441157053419424587570917009997034306191893526430059967097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925970078937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273053176615 : Int) * (-273053176615 : Int) * (3709360744960594011049969 : Int) = (74558037259542382858225 : Int) * 1925970078937 * 1925970078937 := rfl
  have hBridge37 : (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) = N3.frac (74558037259542382858225) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082E2LogY ^ 2) = (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogY) := pow_two q11EdgeS002G030082E2LogY
  have hBridge39 : (q11EdgeS002G030082E2LogY ^ 2) = N3.frac (74558037259542382858225) (3709360744960594011049969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3709360744960594011049969 - (74558037259542382858225 : Int) * 1) * (3709360744960594011049969 : Int) = (3634802707701051628191744 : Int) * 1 * 3709360744960594011049969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2)) = N3.frac (3634802707701051628191744) (3709360744960594011049969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5016998436836174333935112401084781496206390514709328442972531811624130097958428970880218918871090206056441157053419424587570917009997034306191893526430059967097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3709360744960594011049969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4916156922056874770921719740025186997025913602419487564641138556524680191534732499869977198576072953591875889588494069207154376403283780471232122159272057372672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3634802707701051628191744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * 3709360744960594011049969 * (4916156922056874770921719740025186997025913602419487564641138556524680191534732499869977198576072953591875889588494069207154376403283780471232122159272057372672 : Int) = (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * 5016998436836174333935112401084781496206390514709328442972531811624130097958428970880218918871090206056441157053419424587570917009997034306191893526430059967097 * (3634802707701051628191744 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))) = N3.frac (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375) (4916156922056874770921719740025186997025913602419487564641138556524680191534732499869977198576072953591875889588494069207154376403283780471232122159272057372672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4916156922056874770921719740025186997025913602419487564641138556524680191534732499869977198576072953591875889588494069207154376403283780471232122159272057372672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * (2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 : Int) = (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * 1 * 4916156922056874770921719740025186997025913602419487564641138556524680191534732499869977198576072953591875889588494069207154376403283780471232122159272057372672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2)))) = N3.frac (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375) (2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G030082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G030082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G030082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G030082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((413229225581 : Int) * 1099511627776 - (826458451161 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G030082E2LogUp - q11EdgeS002G030082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826458451161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826458451161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826458451161 : Int) = (1 : Int) * 1099511627776 * (826458451161 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082E2LogUp - q11EdgeS002G030082E2LogDown) / q11EdgeS002G030082E2LogDown) = N3.frac (1) (826458451161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-267572361288229030166957318072159237958847966968444520740992698392924824552755694185128269214931184997736820397641966971994342443250092360 : Int) * 2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 - (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * 937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509) * (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) = (-23156493890034011694921186081229879271719444366426893706932738643494977299486161584327836335823462670290051950827997278071600074128705619131130034317424922721895 : Int) * 937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 * 2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) = N3.frac (-23156493890034011694921186081229879271719444366426893706932738643494977299486161584327836335823462670290051950827997278071600074128705619131130034317424922721895) (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23156493890034011694921186081229879271719444366426893706932738643494977299486161584327836335823462670290051950827997278071600074128705619131130034317424922721895 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088) * (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 : Int) = (-64662916236207677383967871994528163047621774054693608082954091716807432437109544564915578878842278965086103516984844861133126230975457833570783299236125050439653723797175859859 : Int) * 81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogK : Rat) * L2.hi)) = N3.frac (-64662916236207677383967871994528163047621774054693608082954091716807432437109544564915578878842278965086103516984844861133126230975457833570783299236125050439653723797175859859) (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-267572361288229030166957318072159237958847966968444520740992698392924824552755694185128269214931184997736820397641966971994342443250092360 : Int) * 2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 + (46904448455718730195709800247478210107404720744298352503175484067192272087318907046270491887379202219966600520116173748074228660657564836771240234375 : Int) * 937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509) * (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) = (-23156493886938318096843749888313032455385882499338182137809047378285395351051471626564788470769610205723024604310201643743932606755806527527730755090523067253145 : Int) * 937298946038316369072238750759558579046391141869815077306484732008938875872391250662932450673928117296592975129269719939685852063350556509 * 2458078461028437385460859870012593498512956801209743782320569278262340095767366249934988599288036476795937944794247034603577188201641890235616061079636028686336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) = N3.frac (-23156493886938318096843749888313032455385882499338182137809047378285395351051471626564788470769610205723024604310201643743932606755806527527730755090523067253145) (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826458451161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23156493886938318096843749888313032455385882499338182137809047378285395351051471626564788470769610205723024604310201643743932606755806527527730755090523067253145 : Int) * 826458451161 + (1 : Int) * 81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088) * (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) = (-23156493886840168469236957658082072149502058974610703748264698071244503893400839291898794135905425320204355696457554786347426889251708276504468650456263442301337 : Int) * 81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 * 826458451161 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogUp - q11EdgeS002G030082E2LogDown) / q11EdgeS002G030082E2LogDown)) = N3.frac (-23156493886840168469236957658082072149502058974610703748264698071244503893400839291898794135905425320204355696457554786347426889251708276504468650456263442301337) (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23156493886840168469236957658082072149502058974610703748264698071244503893400839291898794135905425320204355696457554786347426889251708276504468650456263442301337 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088) * (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 : Int) = (-64662916234684734256408943694826623059267185477786916946799012961843406703296029919913997378675060030749724703277754054557014871744740342940396241797050607969051373547286496621 : Int) * 81116589213938433720208375710415585450927574439921544816578786182657223160323086247854623776505203734265952178210152141918047210654182377775330015627988946649088 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogUp - q11EdgeS002G030082E2LogDown) / q11EdgeS002G030082E2LogDown)) + ((q11EdgeS002G030082E2LogK : Rat) * L2.lo)) = N3.frac (-64662916234684734256408943694826623059267185477786916946799012961843406703296029919913997378675060030749724703277754054557014871744740342940396241797050607969051373547286496621) (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1838126267432 : Int) * 38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 ≤ (-64662916236207677383967871994528163047621774054693608082954091716807432437109544564915578878842278965086103516984844861133126230975457833570783299236125050439653723797175859859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641057999151745671713059387636037005813679958889772677472973487194481517870594075533082643461237579012048861348392518245524632678669383810332878698087097987262654698452156416 rfl
  have hInt115 : (-64662916236207677383967871994528163047621774054693608082954091716807432437109544564915578878842278965086103516984844861133126230975457833570783299236125050439653723797175859859 : Int) * 1099511627776 < ((-1838126267432 : Int)+1) * 38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38038345884752918234483714003332088075690938895595522053943149990101023605421893187123426649382201396448934499996017492053226821986601601685868643951672646012737345301547843583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogK : Rat) * L2.hi))) = N3.frac (-1838126267432) 1099511627776 := root129_rdn_cert (-1838126267432 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1838126267388 : Int)-1) * 38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 < (-64662916234684734256408943694826623059267185477786916946799012961843406703296029919913997378675060030749724703277754054557014871744740342940396241797050607969051373547286496621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11920368183840857872164011145716428574566403195963587066551038870738132569597299124490089738353289426633037935483727899409283345482918901233217592450075256454396792419966255103 rfl
  have hInt119 : (-64662916234684734256408943694826623059267185477786916946799012961843406703296029919913997378675060030749724703277754054557014871744740342940396241797050607969051373547286496621 : Int) * 1099511627776 ≤ (-1838126267388 : Int) * 38679403883904663906196773390968125081504618854485294731416123477295505123292487262656509292843438975460983361344410010298751454665270985496201522649759744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26759035700063806034032762245251696506938215658521707664865084606557372553695188138166419554490149548827945425860682110889468109182352084262983930199684487545603207580033744896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogUp - q11EdgeS002G030082E2LogDown) / q11EdgeS002G030082E2LogDown)) + ((q11EdgeS002G030082E2LogK : Rat) * L2.lo))) = N3.frac (-1838126267388) 1099511627776 := root129_rup_cert (-1838126267388 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082E2LogPositive.lo = N3.frac (-229765783429) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G030082E2LogPositive.hi = N3.frac (-459531566847) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1838126267432 : Int) * 137438953472 = (-229765783429 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogK : Rat) * L2.hi))) = q11EdgeS002G030082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1838126267388 : Int) * 274877906944 = (-459531566847 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082E2LogY * q11EdgeS002G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E2LogY) * q11EdgeS002G030082E2LogP6) / ((1 : Rat) - (q11EdgeS002G030082E2LogY ^ 2))))) + ((q11EdgeS002G030082E2LogUp - q11EdgeS002G030082E2LogDown) / q11EdgeS002G030082E2LogDown)) + ((q11EdgeS002G030082E2LogK : Rat) * L2.lo))) = q11EdgeS002G030082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082E2LogValue : QI := ⟨((-229765783429 : Rat) / 137438953472), ((-459531566847 : Rat) / 274877906944)⟩
theorem q11EdgeS002G030082E2LogValue_exact : logI q11EdgeS002G030082E2LogArgument = q11EdgeS002G030082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082E2LogArgument q11EdgeS002G030082E2LogK q11EdgeS002G030082E2LogPositive q11EdgeS002G030082E2LogValue q11EdgeS002G030082E2LogK_exact q11EdgeS002G030082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E2LogArgument = N3.frac (18616918070284122136875804189269352320561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (18616918070284122136875804189269352320561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18616918070284122136875804189269352320560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082E2LogPositive.lo = N3.frac (-229765783429) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G030082E2LogPositive.hi = N3.frac (-459531566847) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G030082E2LogValue.lo = N3.frac (-229765783429) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G030082E2LogValue.hi = N3.frac (-459531566847) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-229765783429 : Int) * 137438953472 = (-229765783429 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G030082E2LogPositive.lo = q11EdgeS002G030082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-459531566847 : Int) * 274877906944 = (-459531566847 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G030082E2LogPositive.hi = q11EdgeS002G030082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082E2AtanMagnitude : Rat := ((122150282290979897081 : Rat) / 60796600287500000000)
def q11EdgeS002G030082E2AtanReduced : Rat := ((60796600287500000000 : Rat) / 122150282290979897081)
def q11EdgeS002G030082E2AtanRatio : Rat := ((-557081715979897081 : Rat) / 305097164869459794162)
def q11EdgeS002G030082E2AtanDown : Rat := ((-2007615589 : Rat) / 1099511627776)
def q11EdgeS002G030082E2AtanUp : Rat := ((-501903897 : Rat) / 274877906944)
def q11EdgeS002G030082E2AtanIndex : Nat := 2
theorem q11EdgeS002G030082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082E2AtanArgument = q11EdgeS002G030082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082E2AtanArgument = N3.frac (122150282290979897081) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (122150282290979897081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122150282290979897081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082E2AtanMagnitude = N3.frac (122150282290979897081) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122150282290979897081 : Int) * 60796600287500000000 = (122150282290979897081 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082E2AtanArgument = q11EdgeS002G030082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082E2AtanMagnitude = q11EdgeS002G030082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G030082E2AtanMagnitude = N3.frac (122150282290979897081) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (122150282290979897081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61353682003479897080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (122150282290979897081 : Int) = (60796600287500000000 : Int) * 1 * (122150282290979897081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082E2AtanMagnitude) = N3.frac (60796600287500000000) (122150282290979897081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082E2AtanReduced = N3.frac (60796600287500000000) (122150282290979897081) := rfl
  have hInt14 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 122150282290979897081 = (60796600287500000000 : Int) * 122150282290979897081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082E2AtanMagnitude) = q11EdgeS002G030082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082E2AtanIndex_exact : atIdx q11EdgeS002G030082E2AtanReduced = q11EdgeS002G030082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G030082E2AtanReduced = N3.frac (60796600287500000000) (122150282290979897081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (122150282290979897081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122150282290979897080 rfl
  have hInt12 : (1 : Int) * 122150282290979897081 ≤ (60796600287500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364222520009020102919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G030082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (122150282290979897081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122150282290979897080 rfl
  have hInt24 : (3 : Int) * 122150282290979897081 ≤ (60796600287500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119921955427060308757 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G030082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (122150282290979897081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122150282290979897080 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (60796600287500000000 : Int) * 8 < (5 : Int) * 122150282290979897081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124378609154899485404 rfl
  have hBridge37 : q11EdgeS002G030082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G030082E2AtanIndex]
theorem q11EdgeS002G030082E2AtanRatio_exact : (q11EdgeS002G030082E2AtanReduced - (q11EdgeS002G030082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082E2AtanReduced * ((q11EdgeS002G030082E2AtanIndex : Rat) / 4)) = q11EdgeS002G030082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G030082E2AtanReduced = N3.frac (60796600287500000000) (122150282290979897081) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G030082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G030082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G030082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244300564581959794162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 2 - (1 : Int) * 122150282290979897081) * (244300564581959794162 : Int) = (-557081715979897081 : Int) * 122150282290979897081 * 2 := rfl
  have hBridge16 : (q11EdgeS002G030082E2AtanReduced - ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-557081715979897081) (244300564581959794162) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (1 : Int) * (122150282290979897081 : Int) = (30398300143750000000 : Int) * 122150282290979897081 * 2 := rfl
  have hBridge22 : (q11EdgeS002G030082E2AtanReduced * ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (30398300143750000000) (122150282290979897081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 122150282290979897081 + (30398300143750000000 : Int) * 1) * (122150282290979897081 : Int) = (152548582434729897081 : Int) * 1 * 122150282290979897081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082E2AtanReduced * ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (152548582434729897081) (122150282290979897081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (244300564581959794162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (122150282290979897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305097164869459794162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152548582434729897081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-557081715979897081 : Int) * 122150282290979897081 * (305097164869459794162 : Int) = (-557081715979897081 : Int) * 244300564581959794162 * (152548582434729897081 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082E2AtanReduced - ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082E2AtanReduced * ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-557081715979897081) (305097164869459794162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082E2AtanRatio = N3.frac (-557081715979897081) (305097164869459794162) := rfl
  have hInt35 : (305097164869459794162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305097164869459794162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-557081715979897081 : Int) * 305097164869459794162 = (-557081715979897081 : Int) * 305097164869459794162 := rfl
  have hBridge38 : ((q11EdgeS002G030082E2AtanReduced - ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082E2AtanReduced * ((q11EdgeS002G030082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082E2AtanDown_exact : rdn q11EdgeS002G030082E2AtanRatio = q11EdgeS002G030082E2AtanDown := by
  have hBridge1 : q11EdgeS002G030082E2AtanRatio = N3.frac (-557081715979897081) (305097164869459794162) := rfl
  have hInt2 : 0 < (305097164869459794162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-2007615589 : Int) * 305097164869459794162 ≤ (-557081715979897081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10326682345101469562 rfl
  have hInt4 : (-557081715979897081 : Int) * 1099511627776 < ((-2007615589 : Int)+1) * 305097164869459794162 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294770482524358324599 rfl
  have hBridge5 : (rdn q11EdgeS002G030082E2AtanRatio) = N3.frac (-2007615589) 1099511627776 := root129_rdn_cert (-2007615589 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2007615589 : Int) * 1099511627776 = (-2007615589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082E2AtanRatio) = q11EdgeS002G030082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082E2AtanUp_exact : rup q11EdgeS002G030082E2AtanRatio = q11EdgeS002G030082E2AtanUp := by
  have hBridge1 : q11EdgeS002G030082E2AtanRatio = N3.frac (-557081715979897081) (305097164869459794162) := rfl
  have hInt2 : 0 < (305097164869459794162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-2007615588 : Int)-1) * 305097164869459794162 < (-557081715979897081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10326682345101469561 rfl
  have hInt4 : (-557081715979897081 : Int) * 1099511627776 ≤ (-2007615588 : Int) * 305097164869459794162 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294770482524358324600 rfl
  have hBridge5 : (rup q11EdgeS002G030082E2AtanRatio) = N3.frac (-2007615588) 1099511627776 := root129_rup_cert (-2007615588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082E2AtanUp = N3.frac (-501903897) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2007615588 : Int) * 274877906944 = (-501903897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082E2AtanRatio) = q11EdgeS002G030082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082E2AtanH0 : Rat := ((1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G030082E2AtanH1 : Rat := ((352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G030082E2AtanH2 : Rat := ((174917442863713444357157253718538875089464498914203117497016216078206989099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G030082E2AtanH3 : Rat := ((144688286906573477370450877135720438781558238414415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G030082E2AtanH4 : Rat := ((13298147741077742159415647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G030082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082E2AtanP1 : Rat := ((4030520353195816921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082E2AtanP2 : Rat := ((16245094317525732780142930492549920241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082E2AtanP3 : Rat := ((65476183286373174922217840930563126988845303893388197961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082E2AtanP4 : Rat := ((263903089385306853687197456140614255182155247633858962765516189415461498081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082E2AtanP5 : Rat := ((1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082E2AtanP6 : Rat := ((4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082E2AtanH6_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 6 0 = q11EdgeS002G030082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082E2AtanH5_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 5 1 = q11EdgeS002G030082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4030520353195816921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH6)) = q11EdgeS002G030082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E2AtanDown ^ 2) 5 0 q11EdgeS002G030082E2AtanH6 q11EdgeS002G030082E2AtanH5 q11EdgeS002G030082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7116f5960bff4e33 : q11EdgeS002G030082E2AtanH4 = N3.frac (13298147741077742159415647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanH4_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 4 2 = q11EdgeS002G030082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH4 = N3.frac (13298147741077742159415647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7116f5960bff4e33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4030520353195816921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4030520353195816921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH5) = N3.frac (-4030520353195816921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4030520353195816921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298147741077742159415647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH5)) = N3.frac (13298147741077742159415647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298147741077742159415647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298147741077742159415647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH5)) = q11EdgeS002G030082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E2AtanDown ^ 2) 4 1 q11EdgeS002G030082E2AtanH5 q11EdgeS002G030082E2AtanH4 q11EdgeS002G030082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9913e47673247750 : q11EdgeS002G030082E2AtanH3 = N3.frac (144688286906573477370450877135720438781558238414415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanH3_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 3 3 = q11EdgeS002G030082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH3 = N3.frac (144688286906573477370450877135720438781558238414415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9913e47673247750
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E2AtanH4 = N3.frac (13298147741077742159415647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7116f5960bff4e33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4030520353195816921 : Int) * (13298147741077742159415647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-53598455130218816274471884511452054154762887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH4) = N3.frac (-53598455130218816274471884511452054154762887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-53598455130218816274471884511452054154762887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688286906573477370450877135720438781558238414415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH4)) = N3.frac (144688286906573477370450877135720438781558238414415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688286906573477370450877135720438781558238414415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688286906573477370450877135720438781558238414415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH4)) = q11EdgeS002G030082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E2AtanDown ^ 2) 3 2 q11EdgeS002G030082E2AtanH4 q11EdgeS002G030082E2AtanH3 q11EdgeS002G030082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ca107af8ba00e38 : q11EdgeS002G030082E2AtanH2 = N3.frac (174917442863713444357157253718538875089464498914203117497016216078206989099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanH2_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 2 4 = q11EdgeS002G030082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH2 = N3.frac (174917442863713444357157253718538875089464498914203117497016216078206989099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ca107af8ba00e38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E2AtanH3 = N3.frac (144688286906573477370450877135720438781558238414415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9913e47673247750
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4030520353195816921 : Int) * (144688286906573477370450877135720438781558238414415 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-83309869320854317839771002011595491281375296631871404559569952473745 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH3) = N3.frac (-83309869320854317839771002011595491281375296631871404559569952473745) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-83309869320854317839771002011595491281375296631871404559569952473745 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174917442863713444357157253718538875089464498914203117497016216078206989099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH3)) = N3.frac (174917442863713444357157253718538875089464498914203117497016216078206989099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174917442863713444357157253718538875089464498914203117497016216078206989099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174917442863713444357157253718538875089464498914203117497016216078206989099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH3)) = q11EdgeS002G030082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E2AtanDown ^ 2) 2 3 q11EdgeS002G030082E2AtanH3 q11EdgeS002G030082E2AtanH2 q11EdgeS002G030082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9638a9cbd183c5f4 : q11EdgeS002G030082E2AtanH1 = N3.frac (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanH1_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 1 5 = q11EdgeS002G030082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH1 = N3.frac (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9638a9cbd183c5f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E2AtanH2 = N3.frac (174917442863713444357157253718538875089464498914203117497016216078206989099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ca107af8ba00e38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4030520353195816921 : Int) * (174917442863713444357157253718538875089464498914203117497016216078206989099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-705008313591163437732021101634479227205791441883464603563961373311126051429873819753046744179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH2) = N3.frac (-705008313591163437732021101634479227205791441883464603563961373311126051429873819753046744179) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-705008313591163437732021101634479227205791441883464603563961373311126051429873819753046744179 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH2)) = N3.frac (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH2)) = q11EdgeS002G030082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E2AtanDown ^ 2) 1 4 q11EdgeS002G030082E2AtanH2 q11EdgeS002G030082E2AtanH1 q11EdgeS002G030082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3008af64e8fa07c2 : q11EdgeS002G030082E2AtanH0 = N3.frac (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanH0_exact : hsum (-q11EdgeS002G030082E2AtanDown ^ 2) 0 6 = q11EdgeS002G030082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge8 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (-4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E2AtanH0 = N3.frac (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3008af64e8fa07c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E2AtanH1 = N3.frac (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9638a9cbd183c5f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4030520353195816921 : Int) * (352437155918636572431740849496874464430219040397405823576658301329292943627754260879968991297790861 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1420505130152512275914274537250239314590374747318122892172643163994372600426337555487400118944772227649303133502958981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH1) = N3.frac (-1420505130152512275914274537250239314590374747318122892172643163994372600426337555487400118944772227649303133502958981) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1420505130152512275914274537250239314590374747318122892172643163994372600426337555487400118944772227649303133502958981 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH1)) = N3.frac (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082E2AtanDown ^ 2)) * q11EdgeS002G030082E2AtanH1)) = q11EdgeS002G030082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E2AtanDown ^ 2) 0 5 q11EdgeS002G030082E2AtanH1 q11EdgeS002G030082E2AtanH0 q11EdgeS002G030082E2AtanH1_exact hBridge33
theorem q11EdgeS002G030082E2AtanP0_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_912e9ab63996e582 : q11EdgeS002G030082E2AtanP1 = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanP1_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP1 = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_912e9ab63996e582
  have hBridge2 : q11EdgeS002G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge10 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4030520353195816921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E2AtanP0 * (q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4030520353195816921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4030520353195816921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E2AtanP0 * (q11EdgeS002G030082E2AtanDown ^ 2)) = q11EdgeS002G030082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2AtanDown ^ 2) 0 q11EdgeS002G030082E2AtanP0 q11EdgeS002G030082E2AtanP1 q11EdgeS002G030082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f39832ccd0f41091 : q11EdgeS002G030082E2AtanP2 = N3.frac (16245094317525732780142930492549920241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanP2_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP2 = N3.frac (16245094317525732780142930492549920241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f39832ccd0f41091
  have hBridge2 : q11EdgeS002G030082E2AtanP1 = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_912e9ab63996e582
  have hBridge3 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge10 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4030520353195816921 : Int) * (4030520353195816921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16245094317525732780142930492549920241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E2AtanP1 * (q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (16245094317525732780142930492549920241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16245094317525732780142930492549920241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16245094317525732780142930492549920241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E2AtanP1 * (q11EdgeS002G030082E2AtanDown ^ 2)) = q11EdgeS002G030082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2AtanDown ^ 2) 1 q11EdgeS002G030082E2AtanP1 q11EdgeS002G030082E2AtanP2 q11EdgeS002G030082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed6515def2bc24bf : q11EdgeS002G030082E2AtanP3 = N3.frac (65476183286373174922217840930563126988845303893388197961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanP3_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP3 = N3.frac (65476183286373174922217840930563126988845303893388197961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed6515def2bc24bf
  have hBridge2 : q11EdgeS002G030082E2AtanP2 = N3.frac (16245094317525732780142930492549920241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f39832ccd0f41091
  have hBridge3 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge10 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16245094317525732780142930492549920241 : Int) * (4030520353195816921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (65476183286373174922217840930563126988845303893388197961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E2AtanP2 * (q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (65476183286373174922217840930563126988845303893388197961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65476183286373174922217840930563126988845303893388197961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (65476183286373174922217840930563126988845303893388197961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E2AtanP2 * (q11EdgeS002G030082E2AtanDown ^ 2)) = q11EdgeS002G030082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2AtanDown ^ 2) 2 q11EdgeS002G030082E2AtanP2 q11EdgeS002G030082E2AtanP3 q11EdgeS002G030082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_261c6046ceb7b966 : q11EdgeS002G030082E2AtanP4 = N3.frac (263903089385306853687197456140614255182155247633858962765516189415461498081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanP4_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP4 = N3.frac (263903089385306853687197456140614255182155247633858962765516189415461498081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_261c6046ceb7b966
  have hBridge2 : q11EdgeS002G030082E2AtanP3 = N3.frac (65476183286373174922217840930563126988845303893388197961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed6515def2bc24bf
  have hBridge3 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge10 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65476183286373174922217840930563126988845303893388197961 : Int) * (4030520353195816921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (263903089385306853687197456140614255182155247633858962765516189415461498081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E2AtanP3 * (q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (263903089385306853687197456140614255182155247633858962765516189415461498081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263903089385306853687197456140614255182155247633858962765516189415461498081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (263903089385306853687197456140614255182155247633858962765516189415461498081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E2AtanP3 * (q11EdgeS002G030082E2AtanDown ^ 2)) = q11EdgeS002G030082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2AtanDown ^ 2) 3 q11EdgeS002G030082E2AtanP3 q11EdgeS002G030082E2AtanP4 q11EdgeS002G030082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a167d8d2fbd064c3 : q11EdgeS002G030082E2AtanP5 = N3.frac (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanP5_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP5 = N3.frac (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a167d8d2fbd064c3
  have hBridge2 : q11EdgeS002G030082E2AtanP4 = N3.frac (263903089385306853687197456140614255182155247633858962765516189415461498081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_261c6046ceb7b966
  have hBridge3 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge10 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263903089385306853687197456140614255182155247633858962765516189415461498081 : Int) * (4030520353195816921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E2AtanP4 * (q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E2AtanP4 * (q11EdgeS002G030082E2AtanDown ^ 2)) = q11EdgeS002G030082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2AtanDown ^ 2) 4 q11EdgeS002G030082E2AtanP4 q11EdgeS002G030082E2AtanP5 q11EdgeS002G030082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_34a8fc3265db828c : q11EdgeS002G030082E2AtanP6 = N3.frac (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanP6_exact : (q11EdgeS002G030082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G030082E2AtanP6 = N3.frac (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_34a8fc3265db828c
  have hBridge2 : q11EdgeS002G030082E2AtanP5 = N3.frac (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a167d8d2fbd064c3
  have hBridge3 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2007615589 : Int) * (-2007615589 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4030520353195816921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E2AtanDown ^ 2) = (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanDown) := pow_two q11EdgeS002G030082E2AtanDown
  have hBridge10 : (q11EdgeS002G030082E2AtanDown ^ 2) = N3.frac (4030520353195816921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1063666773038734223342461013233795088414100074492501576093536965427017766090329402941268828601 : Int) * (4030520353195816921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E2AtanP5 * (q11EdgeS002G030082E2AtanDown ^ 2)) = N3.frac (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E2AtanP5 * (q11EdgeS002G030082E2AtanDown ^ 2)) = q11EdgeS002G030082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E2AtanDown ^ 2) 5 q11EdgeS002G030082E2AtanP5 q11EdgeS002G030082E2AtanP6 q11EdgeS002G030082E2AtanP5_exact hBridge19
def q11EdgeS002G030082E2AtanSeries : QI := ⟨((-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003 : Rat) / (6435 * 2 ^ 520)), ((-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G030082E2AtanShifted : QI := ⟨((972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709 : Rat) / (613689422607421875 * 2 ^ 520)), ((194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G030082E2AtanPositive : QI := ⟨((467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593 : Rat) / (122737884521484375 * 2 ^ 520)), ((2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS002G030082E2AtanValue : QI := ⟨((152416312781 : Rat) / 137438953472), ((609665251125 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_339037959b1b226a : q11EdgeS002G030082E2AtanSeries.lo = N3.frac (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0afa78ac67734a66 : q11EdgeS002G030082E2AtanSeries.hi = N3.frac (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanSeries_exact : atser q11EdgeS002G030082E2AtanRatio = q11EdgeS002G030082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082E2AtanRatio q11EdgeS002G030082E2AtanDown q11EdgeS002G030082E2AtanUp q11EdgeS002G030082E2AtanH0 q11EdgeS002G030082E2AtanP6 q11EdgeS002G030082E2AtanSeries
    q11EdgeS002G030082E2AtanDown_exact q11EdgeS002G030082E2AtanUp_exact q11EdgeS002G030082E2AtanH0_exact q11EdgeS002G030082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E2AtanDown = N3.frac (-2007615589) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082E2AtanUp = N3.frac (-501903897) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G030082E2AtanH0 = N3.frac (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3008af64e8fa07c2
  have hBridge7 : q11EdgeS002G030082E2AtanP6 = N3.frac (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_34a8fc3265db828c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2007615589 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2007615588 rfl
  have hBridge11 : q11EdgeS002G030082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-2007615589 : Int) * (1278212269147889599367404075866953627553889777075718320728284208844456578525735965004118962473549281788544420823376506262139 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-2566158877592366906140964961172634792617289054044946934067005210898662703281870161040227678272403538278435580863986889588226376884871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanH0) = N3.frac (-2566158877592366906140964961172634792617289054044946934067005210898662703281870161040227678272403538278435580863986889588226376884871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G030082E2AtanDown) = N3.frac (2007615589) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2007615589) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2007615589 : Int) * (4287130577750733897005887552300060495458446849779015597902571267129736058889267964197228588880526622002924557521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) = N3.frac (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) / (13 : Rat)) = N3.frac (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-2566158877592366906140964961172634792617289054044946934067005210898662703281870161040227678272403538278435580863986889588226376884871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanH0) - (((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) / (13 : Rat))) = N3.frac (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-2566158877592366906140964961172634792617289054044946934067005210898662703281870161040227678272403538278435580863986889588226376884871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8606910179970949927819740274778654256325441597344292919423357779073141397281516389720649985633017304862581745270086794869 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-40329844416611217302308312629764408542738476779597020102585496069437123222334214903154974410469381542394067356460742197224890911891142134609585066051897162693 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanH0) + (((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) / (13 : Rat))) = N3.frac (-40329844416611217302308312629764408542738476779597020102585496069437123222334214903154974410469381542394067356460742197224890911891142134609585066051897162693) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-501903897 : Int) * 1099511627776 - (-2007615589 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G030082E2AtanUp - q11EdgeS002G030082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-40329844416611217302308312629764408542738476779597020102585496069437123222334214903154974410469381542394067356460742197224890911891142134609585066051897162693 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanH0) + (((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G030082E2AtanUp - q11EdgeS002G030082E2AtanDown)) = N3.frac (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G030082E2AtanSeries.lo = N3.frac (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_339037959b1b226a
  have hBridge53 : q11EdgeS002G030082E2AtanSeries.hi = N3.frac (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0afa78ac67734a66
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanH0) - (((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) / (13 : Rat))) = q11EdgeS002G030082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G030082E2AtanDown * q11EdgeS002G030082E2AtanH0) + (((-q11EdgeS002G030082E2AtanDown) * q11EdgeS002G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G030082E2AtanUp - q11EdgeS002G030082E2AtanDown)) = q11EdgeS002G030082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_59ddaa289d61fe19 : q11EdgeS002G030082E2AtanShifted.lo = N3.frac (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39952ee64b7f4113 : q11EdgeS002G030082E2AtanShifted.hi = N3.frac (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanShifted_exact : atanS q11EdgeS002G030082E2AtanReduced = q11EdgeS002G030082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082E2AtanReduced q11EdgeS002G030082E2AtanRatio q11EdgeS002G030082E2AtanIndex q11EdgeS002G030082E2AtanSeries q11EdgeS002G030082E2AtanShifted
    q11EdgeS002G030082E2AtanIndex_exact q11EdgeS002G030082E2AtanRatio_exact q11EdgeS002G030082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G030082E2AtanSeries.lo = N3.frac (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_339037959b1b226a
  have hBridge9 : q11EdgeS002G030082E2AtanSeries.hi = N3.frac (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0afa78ac67734a66
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-40329844416611217302308312629764417063579554950837448644128368100304836984521396274004964639593582824804050665161968020668376688578273948565512883437824083003 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G030082E2AtanSeries.lo) = N3.frac (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-40329844396522765381024902620823830369019451602104791054536406713658448187144947763849782644995211769180496522047255895458639293558934411113364950105919880133 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G030082E2AtanSeries.hi) = N3.frac (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G030082E2AtanShifted.lo = N3.frac (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59ddaa289d61fe19
  have hBridge21 : q11EdgeS002G030082E2AtanShifted.hi = N3.frac (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39952ee64b7f4113
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G030082E2AtanSeries.lo) = q11EdgeS002G030082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G030082E2AtanSeries.hi) = q11EdgeS002G030082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G030082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3765879432d0514d : q11EdgeS002G030082E2AtanPositive.lo = N3.frac (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_508562bba1fbf469 : q11EdgeS002G030082E2AtanPositive.hi = N3.frac (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E2AtanPositive_exact : atanP q11EdgeS002G030082E2AtanMagnitude = q11EdgeS002G030082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082E2AtanMagnitude q11EdgeS002G030082E2AtanReduced q11EdgeS002G030082E2AtanShifted q11EdgeS002G030082E2AtanPositive
    q11EdgeS002G030082E2AtanReduced_exact q11EdgeS002G030082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E2AtanMagnitude = N3.frac (122150282290979897081) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (122150282290979897081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61353682003479897080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082E2AtanShifted.lo = N3.frac (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59ddaa289d61fe19
  have hBridge24 : q11EdgeS002G030082E2AtanShifted.hi = N3.frac (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39952ee64b7f4113
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (194558724344984136640579747569986382377774293012065763627502625141906015693230479092735267484473768646756936013169219886441859693605658934477733544797926365314985164774567183 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082E2AtanShifted.hi) = N3.frac (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (972793621723004899135423333446206209273847435407754561215157820088873352205766583210669910879401969168068137842207284300464037440032095141006432394388249332188543059435478709 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082E2AtanShifted.lo) = N3.frac (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082E2AtanPositive.lo = N3.frac (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3765879432d0514d
  have hBridge46 : q11EdgeS002G030082E2AtanPositive.hi = N3.frac (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508562bba1fbf469
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082E2AtanShifted.hi) = q11EdgeS002G030082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082E2AtanShifted.lo) = q11EdgeS002G030082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082E2AtanValue_exact : atanI q11EdgeS002G030082E2AtanArgument = q11EdgeS002G030082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082E2AtanArgument q11EdgeS002G030082E2AtanMagnitude q11EdgeS002G030082E2AtanPositive q11EdgeS002G030082E2AtanValue
    q11EdgeS002G030082E2AtanMagnitude_exact q11EdgeS002G030082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E2AtanArgument = N3.frac (122150282290979897081) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (122150282290979897081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122150282290979897081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082E2AtanPositive.lo = N3.frac (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3765879432d0514d
  have hBridge10 : q11EdgeS002G030082E2AtanPositive.hi = N3.frac (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508562bba1fbf469
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1219330502248 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 331661467220962177843910835498986142566977412418208563248743860267281786967909079098948593522869019969073049128848590397066114308570484967292514067267108342011596069475975168 rfl
  have hInt13 : (467194789325315775644362213226167859248780930243132138026434012763025902997760996696082045306951584252862401872483725668136117890958115220010945654591072038784583970429604593 : Int) * 1099511627776 < ((1219330502248 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89623904015271280826786678482725868323304418907533875157755738806690632629372536114528267359474845056246067118368390741820146608884965118670867433485582857988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS002G030082E2AtanPositive.lo) = N3.frac (1219330502248) 1099511627776 := root129_rdn_cert (1219330502248 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1219330502250 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1658307350001055817804580058195067493824008187605449133518593780247941336835029250122248549846231036873532982113226314927698505294483213732999933854842899400714298463119998975 rfl
  have hInt17 : (2335973946628494662299818604815470835325696118717777747326782415218929802209353285710265963567656835710365473108116040098058828388967200159909120125493128940458387154104197451 : Int) * 1099511627776 ≤ (1219330502250 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 448119506180111475548907511713492560627400969023263058513904215121920761151378825945135754565488288253062599122858590766732799292794036696816973648920556599285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS002G030082E2AtanPositive.hi) = N3.frac (1219330502250) 1099511627776 := root129_rup_cert (1219330502250 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082E2AtanValue.lo = N3.frac (152416312781) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G030082E2AtanValue.hi = N3.frac (609665251125) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1219330502248 : Int) * 137438953472 = (152416312781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082E2AtanPositive.lo) = q11EdgeS002G030082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1219330502250 : Int) * 549755813888 = (609665251125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082E2AtanPositive.hi) = q11EdgeS002G030082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082E2 : EV := ⟨⟨((-547848544841 : Rat) / 1099511627776), ((-547848544831 : Rat) / 1099511627776)⟩, ⟨((-229765783429 : Rat) / 274877906944), ((-459531566847 : Rat) / 549755813888)⟩, ⟨((152416312781 : Rat) / 137438953472), ((609665251125 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G030082E2AtU_exact : edge q11EdgeS002G030082E2U q11EdgeS002G030082Y = q11EdgeS002G030082E2 := by
  refine q11Edge082_exact q11EdgeS002G030082E2U q11EdgeS002G030082Y q11EdgeS002G030082E2LogArgument q11EdgeS002G030082E2AtanArgument q11EdgeS002G030082E2LogValue q11EdgeS002G030082E2AtanValue q11EdgeS002G030082E2
    q11EdgeS002G030082E2LogArgument_exact q11EdgeS002G030082E2AtanArgument_exact q11EdgeS002G030082E2LogValue_exact q11EdgeS002G030082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E2U = N3.frac (122150282290979897081) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (122150282290979897081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122150282290979897081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082E2LogValue.lo = N3.frac (-229765783429) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G030082E2LogValue.hi = N3.frac (-459531566847) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-229765783429 : Int) * (274877906944 : Int) = (-229765783429 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) = N3.frac (-229765783429) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-459531566847 : Int) * (549755813888 : Int) = (-459531566847 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) = N3.frac (-459531566847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082E2AtanValue.lo = N3.frac (152416312781) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G030082E2AtanValue.hi = N3.frac (609665251125) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-229765783429 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-504643690373 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) - (1 : Rat)) = N3.frac (-504643690373) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (122150282290979897081 : Int) * (-504643690373 : Int) * (86519325574508741847081287680000 : Int) = (-61642369235423804273311570501213 : Int) * 314755472843930845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) - (1 : Rat))) = N3.frac (-61642369235423804273311570501213) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270372892420339818272129024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (152416312781 : Int) * (270372892420339818272129024 : Int) = (57914960284006465778359375 : Int) * 62951094568786169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.lo) = N3.frac (57914960284006465778359375) (270372892420339818272129024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270372892420339818272129024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86519325574508741847081287680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-61642369235423804273311570501213 : Int) * 270372892420339818272129024 + (57914960284006465778359375 : Int) * 86519325574508741847081287680000) * (86519325574508741847081287680000 : Int) = (-43109581944541735224236570501213 : Int) * 86519325574508741847081287680000 * 270372892420339818272129024 := rfl
  have hBridge57 : ((q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.lo)) = N3.frac (-43109581944541735224236570501213) (86519325574508741847081287680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-459531566847 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1009287380735 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1009287380735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (122150282290979897081 : Int) * (-1009287380735 : Int) * (34607730229803496738832515072000 : Int) = (-24656947693900791088284472426907 : Int) * 314755472843930845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) - (1 : Rat))) = N3.frac (-24656947693900791088284472426907) (34607730229803496738832515072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (609665251125 : Int) * (1081491569681359273088516096 : Int) = (231659841136405841865234375 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.hi) = N3.frac (231659841136405841865234375) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34607730229803496738832515072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-24656947693900791088284472426907 : Int) * 1081491569681359273088516096 + (231659841136405841865234375 : Int) * 34607730229803496738832515072000) * (34607730229803496738832515072000 : Int) = (-17243832777535804148596972426907 : Int) * 34607730229803496738832515072000 * 1081491569681359273088516096 := rfl
  have hBridge77 : ((q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.hi)) = N3.frac (-17243832777535804148596972426907) (34607730229803496738832515072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86519325574508741847081287680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-547848544841 : Int) * 86519325574508741847081287680000 ≤ (-43109581944541735224236570501213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33387889589257999832011046387712 rfl
  have hInt80 : (-43109581944541735224236570501213 : Int) * 1099511627776 < ((-547848544841 : Int)+1) * 86519325574508741847081287680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53131435985250742015070241292287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.lo))) = N3.frac (-547848544841) 1099511627776 := root129_rdn_cert (-547848544841 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34607730229803496738832515072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-547848544831 : Int)-1) * 34607730229803496738832515072000 < (-17243832777535804148596972426907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10727340129659989068002956935167 rfl
  have hInt84 : (-17243832777535804148596972426907 : Int) * 1099511627776 ≤ (-547848544831 : Int) * 34607730229803496738832515072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23880390100143507670829558136832 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.hi))) = N3.frac (-547848544831) 1099511627776 := root129_rup_cert (-547848544831 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082E2.g.lo = N3.frac (-547848544841) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-547848544841 : Int) * 1099511627776 = (-547848544841 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.lo))) = q11EdgeS002G030082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082E2.g.hi = N3.frac (-547848544831) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-547848544831 : Int) * 1099511627776 = (-547848544831 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E2AtanValue.hi))) = q11EdgeS002G030082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082E2.l.lo = N3.frac (-229765783429) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-229765783429 : Int) * 274877906944 = (-229765783429 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.lo) = q11EdgeS002G030082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082E2.l.hi = N3.frac (-459531566847) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-459531566847 : Int) * 549755813888 = (-459531566847 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E2LogValue.hi) = q11EdgeS002G030082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082E2.a.lo = N3.frac (152416312781) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (152416312781 : Int) * 137438953472 = (152416312781 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G030082E2AtanValue.lo = q11EdgeS002G030082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082E2.a.hi = N3.frac (609665251125) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (609665251125 : Int) * 549755813888 = (609665251125 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G030082E2AtanValue.hi = q11EdgeS002G030082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082E2_exact : edge (q11EdgeS002G030082X - 2) q11EdgeS002G030082Y = q11EdgeS002G030082E2 := by
  rw [q11EdgeS002G030082E2U_exact]
  exact q11EdgeS002G030082E2AtU_exact

end Li2Lean.P0.Q11Data
end
