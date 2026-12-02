/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082E2U : Rat := ((2030670156583052950489 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082E2LogArgument : Rat := ((4139837989940780027193966555641928285339121 : Rat) / 25006185125403884629324626977491878025000000)
def q11EdgeS000G014082E2AtanArgument : Rat := ((2030670156583052950489 : Rat) / 127344827550000000000)
theorem q11EdgeS000G014082E2U_exact : q11EdgeS000G014082X - 2 = q11EdgeS000G014082E2U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 1 - (2 : Int) * 5000618474289343805000) * (5000618474289343805000 : Int) = (2030670156583052950489 : Int) * 5000618474289343805000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082X - (2 : Rat)) = N3.frac (2030670156583052950489) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082E2U = N3.frac (2030670156583052950489) (5000618474289343805000) := rfl
  have hInt9 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2030670156583052950489 : Int) * 5000618474289343805000 = (2030670156583052950489 : Int) * 5000618474289343805000 := rfl
  have hBridge12 : (q11EdgeS000G014082X - (2 : Rat)) = q11EdgeS000G014082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082E2LogArgument_exact : q11EdgeS000G014082E2U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082E2LogArgument := by
  have hBridge1 : q11EdgeS000G014082E2U = N3.frac (2030670156583052950489) (5000618474289343805000) := rfl
  have hInt2 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2030670156583052950489 : Int) * (2030670156583052950489 : Int) * (25006185125403884629324626977491878025000000 : Int) = (4123621284837040788191466555641928285339121 : Int) * 5000618474289343805000 * 5000618474289343805000 := rfl
  have hBridge6 : (q11EdgeS000G014082E2U * q11EdgeS000G014082E2U) = N3.frac (4123621284837040788191466555641928285339121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2U ^ 2) = (q11EdgeS000G014082E2U * q11EdgeS000G014082E2U) := pow_two q11EdgeS000G014082E2U
  have hBridge8 : (q11EdgeS000G014082E2U ^ 2) = N3.frac (4123621284837040788191466555641928285339121) (25006185125403884629324626977491878025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4123621284837040788191466555641928285339121 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 25006185125403884629324626977491878025000000) * (25006185125403884629324626977491878025000000 : Int) = (4139837989940780027193966555641928285339121 : Int) * 25006185125403884629324626977491878025000000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082E2U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (4139837989940780027193966555641928285339121) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082E2LogArgument = N3.frac (4139837989940780027193966555641928285339121) (25006185125403884629324626977491878025000000) := rfl
  have hInt23 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4139837989940780027193966555641928285339121 : Int) * 25006185125403884629324626977491878025000000 = (4139837989940780027193966555641928285339121 : Int) * 25006185125403884629324626977491878025000000 := rfl
  have hBridge26 : ((q11EdgeS000G014082E2U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082E2AtanArgument_exact : q11EdgeS000G014082E2U / q11EdgeS000G014082Y = q11EdgeS000G014082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G014082E2U = N3.frac (2030670156583052950489) (5000618474289343805000) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2030670156583052950489 : Int) * 1000123694857868761 * (127344827550000000000 : Int) = (2030670156583052950489 : Int) * 5000618474289343805000 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082E2U / q11EdgeS000G014082Y) = N3.frac (2030670156583052950489) (127344827550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082E2AtanArgument = N3.frac (2030670156583052950489) (127344827550000000000) := rfl
  have hInt10 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2030670156583052950489 : Int) * 127344827550000000000 = (2030670156583052950489 : Int) * 127344827550000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082E2U / q11EdgeS000G014082Y) = q11EdgeS000G014082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082E2LogK : Int := -3
def q11EdgeS000G014082E2LogDown : Rat := ((364053931795 : Rat) / 274877906944)
def q11EdgeS000G014082E2LogUp : Rat := ((1456215727181 : Rat) / 1099511627776)
def q11EdgeS000G014082E2LogY : Rat := ((89176024851 : Rat) / 638931838739)
theorem q11EdgeS000G014082E2LogK_exact : logRed q11EdgeS000G014082E2LogArgument = q11EdgeS000G014082E2LogK := by
  have hBridge1 : q11EdgeS000G014082E2LogArgument = N3.frac (4139837989940780027193966555641928285339121) (25006185125403884629324626977491878025000000) := rfl
  have hInt2 : (25006185125403884629324626977491878025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4719005978992921330915829639544334343332719 : Int) * 4139837989940780027193966555641928285339121 + (781243525496656340112244977651735851051290 : Int) * 25006185125403884629324626977491878025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082E2LogArgument.num = (4139837989940780027193966555641928285339121 : Int) ∧ q11EdgeS000G014082E2LogArgument.den = (25006185125403884629324626977491878025000000 : Nat) := N3.canonical hInt2 (-4719005978992921330915829639544334343332719) (781243525496656340112244977651735851051290) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4139837989940780027193966555641928285339121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4139837989940780027193966555641928285339121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4139837989940780027193966555641928285339121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25006185125403884629324626977491878025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25006185125403884629324626977491878025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25006185125403884629324626977491878025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125773140675485578665578372186484753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4139837989940780027193966555641928285339121 : Int) * 8 * (3125773140675485578665578372186484753125000 : Int) = (4139837989940780027193966555641928285339121 : Int) * 25006185125403884629324626977491878025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G014082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4139837989940780027193966555641928285339121) (3125773140675485578665578372186484753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125773140675485578665578372186484753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125773140675485578665578372186484753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4139837989940780027193966555641928285339121 : Int) * 3 ≤ (4 : Int) * 3125773140675485578665578372186484753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83578592879602233080413821820154156482637 rfl
  have hBridge43 : (q11EdgeS000G014082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125773140675485578665578372186484753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125773140675485578665578372186484753124999 rfl
  have hInt46 : (2 : Int) * 3125773140675485578665578372186484753125000 ≤ (4139837989940780027193966555641928285339121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6167967688471368924250742922552815349767363 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G014082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4139837989940780027193966555641928285339121 : Int) - (Nat.log2 25006185125403884629324626977491878025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G014082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G014082E2LogDown_exact : rdn (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK) = q11EdgeS000G014082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G014082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G014082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G014082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G014082E2LogArgument = N3.frac (4139837989940780027193966555641928285339121) (25006185125403884629324626977491878025000000) := rfl
  have hInt11 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125773140675485578665578372186484753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4139837989940780027193966555641928285339121 : Int) * 8 * (3125773140675485578665578372186484753125000 : Int) = (4139837989940780027193966555641928285339121 : Int) * 25006185125403884629324626977491878025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK) = N3.frac (4139837989940780027193966555641928285339121) (3125773140675485578665578372186484753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125773140675485578665578372186484753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1456215727180 : Int) * 3125773140675485578665578372186484753125000 ≤ (4139837989940780027193966555641928285339121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246293207089409991138064268768874445524896 rfl
  have hInt19 : (4139837989940780027193966555641928285339121 : Int) * 1099511627776 < ((1456215727180 : Int)+1) * 3125773140675485578665578372186484753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2879479933586075587527514103417610307600103 rfl
  have hBridge20 : (rdn (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK)) = N3.frac (1456215727180) 1099511627776 := root129_rdn_cert (1456215727180 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G014082E2LogDown = N3.frac (364053931795) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1456215727180 : Int) * 274877906944 = (364053931795 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK)) = q11EdgeS000G014082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G014082E2LogUp_exact : rup (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK) = q11EdgeS000G014082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G014082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G014082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G014082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G014082E2LogArgument = N3.frac (4139837989940780027193966555641928285339121) (25006185125403884629324626977491878025000000) := rfl
  have hInt18 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125773140675485578665578372186484753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4139837989940780027193966555641928285339121 : Int) * 8 * (3125773140675485578665578372186484753125000 : Int) = (4139837989940780027193966555641928285339121 : Int) * 25006185125403884629324626977491878025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK) = N3.frac (4139837989940780027193966555641928285339121) (3125773140675485578665578372186484753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125773140675485578665578372186484753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1456215727181 : Int)-1) * 3125773140675485578665578372186484753125000 < (4139837989940780027193966555641928285339121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246293207089409991138064268768874445524895 rfl
  have hInt26 : (4139837989940780027193966555641928285339121 : Int) * 1099511627776 ≤ (1456215727181 : Int) * 3125773140675485578665578372186484753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2879479933586075587527514103417610307600104 rfl
  have hBridge27 : (rup (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK)) = N3.frac (1456215727181) 1099511627776 := root129_rup_cert (1456215727181 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G014082E2LogUp = N3.frac (1456215727181) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1456215727181 : Int) * 1099511627776 = (1456215727181 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G014082E2LogArgument / pow2z q11EdgeS000G014082E2LogK)) = q11EdgeS000G014082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G014082E2LogY_exact : logCoordinate q11EdgeS000G014082E2LogDown = q11EdgeS000G014082E2LogY := by
  have hBridge1 : q11EdgeS000G014082E2LogDown = N3.frac (364053931795) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((364053931795 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (89176024851 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082E2LogDown - (1 : Rat)) = N3.frac (89176024851) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((364053931795 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (638931838739 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082E2LogDown + (1 : Rat)) = N3.frac (638931838739) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89176024851 : Int) * 274877906944 * (638931838739 : Int) = (89176024851 : Int) * 274877906944 * (638931838739 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082E2LogDown - (1 : Rat)) / (q11EdgeS000G014082E2LogDown + (1 : Rat))) = N3.frac (89176024851) (638931838739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082E2LogDown = ((q11EdgeS000G014082E2LogDown - (1 : Rat)) / (q11EdgeS000G014082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082E2LogDown = N3.frac (89176024851) (638931838739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt23 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89176024851 : Int) * 638931838739 = (89176024851 : Int) * 638931838739 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082E2LogDown = q11EdgeS000G014082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082E2LogH0 : Rat := ((4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132 : Rat) / 4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385)
def q11EdgeS000G014082E2LogH1 : Rat := ((10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041 : Rat) / 32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555)
def q11EdgeS000G014082E2LogH2 : Rat := ((5312645679719814772402939859798898354899442173680311387556446262320947552 : Rat) / 26193160856578585592761319734585636193839921150923860801884452729176100985)
def q11EdgeS000G014082E2LogH3 : Rat := ((1861421683207681424455148079312739084732899279271 : Rat) / 12832428275055047939822298996739427305175384867357)
def q11EdgeS000G014082E2LogH4 : Rat := ((4562144110772430038361140 : Rat) / 40415155560885550609901979)
def q11EdgeS000G014082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082E2LogP1 : Rat := ((7952363408226169572201 : Rat) / 408233894554399501110121)
def q11EdgeS000G014082E2LogP2 : Rat := ((63240083776494539723999645517405583351984401 : Rat) / 166654912663052570647042844113499055911368634641)
def q11EdgeS000G014082E2LogP3 : Rat := ((502908128157352610906622370966376788582562002785325767578595236601 : Rat) / 68034184043061261279899531778144509594389405586815222862037539556301561)
def q11EdgeS000G014082E2LogP4 : Rat := ((3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801 : Rat) / 27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881)
def q11EdgeS000G014082E2LogP5 : Rat := ((31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001 : Rat) / 11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601)
def q11EdgeS000G014082E2LogP6 : Rat := ((252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201 : Rat) / 4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721)
theorem q11EdgeS000G014082E2LogH6_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 6 0 = q11EdgeS000G014082E2LogH6 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082E2LogH5_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 5 1 = q11EdgeS000G014082E2LogH5 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7952363408226169572201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 408233894554399501110121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH6)) = q11EdgeS000G014082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 5 0 q11EdgeS000G014082E2LogH6 q11EdgeS000G014082E2LogH5 q11EdgeS000G014082E2LogH6_exact hBridge32
theorem q11EdgeS000G014082E2LogH4_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 4 2 = q11EdgeS000G014082E2LogH4 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH4 = N3.frac (4562144110772430038361140) (40415155560885550609901979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4490572840098394512211331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7952363408226169572201 : Int) * (1 : Int) * (4490572840098394512211331 : Int) = (7952363408226169572201 : Int) * 408233894554399501110121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH5) = N3.frac (7952363408226169572201) (4490572840098394512211331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4490572840098394512211331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40415155560885550609901979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4490572840098394512211331 + (7952363408226169572201 : Int) * 9) * (40415155560885550609901979 : Int) = (4562144110772430038361140 : Int) * 9 * 4490572840098394512211331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH5)) = N3.frac (4562144110772430038361140) (40415155560885550609901979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40415155560885550609901979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40415155560885550609901979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4562144110772430038361140 : Int) * 40415155560885550609901979 = (4562144110772430038361140 : Int) * 40415155560885550609901979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH5)) = q11EdgeS000G014082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 4 1 q11EdgeS000G014082E2LogH5 q11EdgeS000G014082E2LogH4 q11EdgeS000G014082E2LogH5_exact hBridge32
theorem q11EdgeS000G014082E2LogH3_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 3 3 = q11EdgeS000G014082E2LogH3 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH3 = N3.frac (1861421683207681424455148079312739084732899279271) (12832428275055047939822298996739427305175384867357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E2LogH4 = N3.frac (4562144110772430038361140) (40415155560885550609901979) := rfl
  have hInt19 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40415155560885550609901979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1833204039293578277117471285248489615025054981051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7952363408226169572201 : Int) * (4562144110772430038361140 : Int) * (1833204039293578277117471285248489615025054981051 : Int) = (4031091987729021048239542009178495672549185460 : Int) * 408233894554399501110121 * 40415155560885550609901979 := rfl
  have hBridge23 : ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH4) = N3.frac (4031091987729021048239542009178495672549185460) (1833204039293578277117471285248489615025054981051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1833204039293578277117471285248489615025054981051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12832428275055047939822298996739427305175384867357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1833204039293578277117471285248489615025054981051 + (4031091987729021048239542009178495672549185460 : Int) * 7) * (12832428275055047939822298996739427305175384867357 : Int) = (1861421683207681424455148079312739084732899279271 : Int) * 7 * 1833204039293578277117471285248489615025054981051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH4)) = N3.frac (1861421683207681424455148079312739084732899279271) (12832428275055047939822298996739427305175384867357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12832428275055047939822298996739427305175384867357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12832428275055047939822298996739427305175384867357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1861421683207681424455148079312739084732899279271 : Int) * 12832428275055047939822298996739427305175384867357 = (1861421683207681424455148079312739084732899279271 : Int) * 12832428275055047939822298996739427305175384867357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH4)) = q11EdgeS000G014082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 3 2 q11EdgeS000G014082E2LogH4 q11EdgeS000G014082E2LogH3 q11EdgeS000G014082E2LogH4_exact hBridge32
theorem q11EdgeS000G014082E2LogH2_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 2 4 = q11EdgeS000G014082E2LogH2 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH2 = N3.frac (5312645679719814772402939859798898354899442173680311387556446262320947552) (26193160856578585592761319734585636193839921150923860801884452729176100985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E2LogH3 = N3.frac (1861421683207681424455148079312739084732899279271) (12832428275055047939822298996739427305175384867357) := rfl
  have hInt19 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12832428275055047939822298996739427305175384867357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5238632171315717118552263946917127238767984230184772160376890545835220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7952363408226169572201 : Int) * (1861421683207681424455148079312739084732899279271 : Int) * (5238632171315717118552263946917127238767984230184772160376890545835220197 : Int) = (14802701680819530770135182576354223226291588699107845435911143297145471 : Int) * 408233894554399501110121 * 12832428275055047939822298996739427305175384867357 := rfl
  have hBridge23 : ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH3) = N3.frac (14802701680819530770135182576354223226291588699107845435911143297145471) (5238632171315717118552263946917127238767984230184772160376890545835220197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5238632171315717118552263946917127238767984230184772160376890545835220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26193160856578585592761319734585636193839921150923860801884452729176100985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5238632171315717118552263946917127238767984230184772160376890545835220197 + (14802701680819530770135182576354223226291588699107845435911143297145471 : Int) * 5) * (26193160856578585592761319734585636193839921150923860801884452729176100985 : Int) = (5312645679719814772402939859798898354899442173680311387556446262320947552 : Int) * 5 * 5238632171315717118552263946917127238767984230184772160376890545835220197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH3)) = N3.frac (5312645679719814772402939859798898354899442173680311387556446262320947552) (26193160856578585592761319734585636193839921150923860801884452729176100985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26193160856578585592761319734585636193839921150923860801884452729176100985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26193160856578585592761319734585636193839921150923860801884452729176100985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5312645679719814772402939859798898354899442173680311387556446262320947552 : Int) * 26193160856578585592761319734585636193839921150923860801884452729176100985 = (5312645679719814772402939859798898354899442173680311387556446262320947552 : Int) * 26193160856578585592761319734585636193839921150923860801884452729176100985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH3)) = q11EdgeS000G014082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 2 3 q11EdgeS000G014082E2LogH3 q11EdgeS000G014082E2LogH2 q11EdgeS000G014082E2LogH3_exact hBridge32
theorem q11EdgeS000G014082E2LogH1_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 1 5 = q11EdgeS000G014082E2LogH1 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH1 = N3.frac (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041) (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E2LogH2 = N3.frac (5312645679719814772402939859798898354899442173680311387556446262320947552) (26193160856578585592761319734585636193839921150923860801884452729176100985) := rfl
  have hInt19 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26193160856578585592761319734585636193839921150923860801884452729176100985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10692936067170926824929569254428896036894808262219305795920632750309574044921421936199209901569185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7952363408226169572201 : Int) * (5312645679719814772402939859798898354899442173680311387556446262320947552 : Int) * (10692936067170926824929569254428896036894808262219305795920632750309574044921421936199209901569185 : Int) = (42248089104274701489232708541306742605099169220405978477244403359259582630300951349196798201952 : Int) * 408233894554399501110121 * 26193160856578585592761319734585636193839921150923860801884452729176100985 := rfl
  have hBridge23 : ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH2) = N3.frac (42248089104274701489232708541306742605099169220405978477244403359259582630300951349196798201952) (10692936067170926824929569254428896036894808262219305795920632750309574044921421936199209901569185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10692936067170926824929569254428896036894808262219305795920632750309574044921421936199209901569185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10692936067170926824929569254428896036894808262219305795920632750309574044921421936199209901569185 + (42248089104274701489232708541306742605099169220405978477244403359259582630300951349196798201952 : Int) * 3) * (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 : Int) = (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041 : Int) * 3 * 10692936067170926824929569254428896036894808262219305795920632750309574044921421936199209901569185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH2)) = N3.frac (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041) (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041 : Int) * 32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 = (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041 : Int) * 32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH2)) = q11EdgeS000G014082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 1 4 q11EdgeS000G014082E2LogH2 q11EdgeS000G014082E2LogH1 q11EdgeS000G014082E2LogH2_exact hBridge32
theorem q11EdgeS000G014082E2LogH0_exact : hsum (q11EdgeS000G014082E2LogY ^ 2) 0 6 = q11EdgeS000G014082E2LogH0 := by
  have hBridge1 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt2 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge6 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge8 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082E2LogH0 = N3.frac (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132) (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082E2LogH1 = N3.frac (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041) (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555) := rfl
  have hInt19 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7952363408226169572201 : Int) * (10819680334483750929397267380052816264710105769880523731352365960387352792812324790246800296175041 : Int) * (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) = (28680676660217621311375527714737220429650948129194094949445839073603651571999113055590385349958781430498239039861211747 : Int) * 408233894554399501110121 * 32078808201512780474788707763286688110684424786657917387761898250928722134764265808597629704707555 := rfl
  have hBridge23 : ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH1) = N3.frac (28680676660217621311375527714737220429650948129194094949445839073603651571999113055590385349958781430498239039861211747) (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 + (28680676660217621311375527714737220429650948129194094949445839073603651571999113055590385349958781430498239039861211747 : Int) * 1) * (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) = (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132 : Int) * 1 * 4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH1)) = N3.frac (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132) (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132 : Int) * 4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 = (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132 : Int) * 4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082E2LogY ^ 2) * q11EdgeS000G014082E2LogH1)) = q11EdgeS000G014082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 0 5 q11EdgeS000G014082E2LogH1 q11EdgeS000G014082E2LogH0 q11EdgeS000G014082E2LogH1_exact hBridge32
theorem q11EdgeS000G014082E2LogP0_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082E2LogP0 := by
  have hBridge1 : q11EdgeS000G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082E2LogP1_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082E2LogP1 := by
  have hBridge1 : q11EdgeS000G014082E2LogP1 = N3.frac (7952363408226169572201) (408233894554399501110121) := rfl
  have hBridge2 : q11EdgeS000G014082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt4 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge8 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge10 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7952363408226169572201 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 1 * 408233894554399501110121 := rfl
  have hBridge15 : (q11EdgeS000G014082E2LogP0 * (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7952363408226169572201 : Int) * 408233894554399501110121 = (7952363408226169572201 : Int) * 408233894554399501110121 := rfl
  have hBridge19 : (q11EdgeS000G014082E2LogP0 * (q11EdgeS000G014082E2LogY ^ 2)) = q11EdgeS000G014082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 0 q11EdgeS000G014082E2LogP0 q11EdgeS000G014082E2LogP1 q11EdgeS000G014082E2LogP0_exact hBridge19
theorem q11EdgeS000G014082E2LogP2_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082E2LogP2 := by
  have hBridge1 : q11EdgeS000G014082E2LogP2 = N3.frac (63240083776494539723999645517405583351984401) (166654912663052570647042844113499055911368634641) := rfl
  have hBridge2 : q11EdgeS000G014082E2LogP1 = N3.frac (7952363408226169572201) (408233894554399501110121) := rfl
  have hBridge3 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt4 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge8 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge10 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge9.trans hBridge8
  have hInt11 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166654912663052570647042844113499055911368634641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7952363408226169572201 : Int) * (7952363408226169572201 : Int) * (166654912663052570647042844113499055911368634641 : Int) = (63240083776494539723999645517405583351984401 : Int) * 408233894554399501110121 * 408233894554399501110121 := rfl
  have hBridge15 : (q11EdgeS000G014082E2LogP1 * (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (63240083776494539723999645517405583351984401) (166654912663052570647042844113499055911368634641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166654912663052570647042844113499055911368634641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166654912663052570647042844113499055911368634641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63240083776494539723999645517405583351984401 : Int) * 166654912663052570647042844113499055911368634641 = (63240083776494539723999645517405583351984401 : Int) * 166654912663052570647042844113499055911368634641 := rfl
  have hBridge19 : (q11EdgeS000G014082E2LogP1 * (q11EdgeS000G014082E2LogY ^ 2)) = q11EdgeS000G014082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 1 q11EdgeS000G014082E2LogP1 q11EdgeS000G014082E2LogP2 q11EdgeS000G014082E2LogP1_exact hBridge19
theorem q11EdgeS000G014082E2LogP3_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082E2LogP3 := by
  have hBridge1 : q11EdgeS000G014082E2LogP3 = N3.frac (502908128157352610906622370966376788582562002785325767578595236601) (68034184043061261279899531778144509594389405586815222862037539556301561) := rfl
  have hBridge2 : q11EdgeS000G014082E2LogP2 = N3.frac (63240083776494539723999645517405583351984401) (166654912663052570647042844113499055911368634641) := rfl
  have hBridge3 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt4 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge8 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge10 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge9.trans hBridge8
  have hInt11 : (166654912663052570647042844113499055911368634641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68034184043061261279899531778144509594389405586815222862037539556301561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63240083776494539723999645517405583351984401 : Int) * (7952363408226169572201 : Int) * (68034184043061261279899531778144509594389405586815222862037539556301561 : Int) = (502908128157352610906622370966376788582562002785325767578595236601 : Int) * 166654912663052570647042844113499055911368634641 * 408233894554399501110121 := rfl
  have hBridge15 : (q11EdgeS000G014082E2LogP2 * (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (502908128157352610906622370966376788582562002785325767578595236601) (68034184043061261279899531778144509594389405586815222862037539556301561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68034184043061261279899531778144509594389405586815222862037539556301561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68034184043061261279899531778144509594389405586815222862037539556301561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (502908128157352610906622370966376788582562002785325767578595236601 : Int) * 68034184043061261279899531778144509594389405586815222862037539556301561 = (502908128157352610906622370966376788582562002785325767578595236601 : Int) * 68034184043061261279899531778144509594389405586815222862037539556301561 := rfl
  have hBridge19 : (q11EdgeS000G014082E2LogP2 * (q11EdgeS000G014082E2LogY ^ 2)) = q11EdgeS000G014082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 2 q11EdgeS000G014082E2LogP2 q11EdgeS000G014082E2LogP3 q11EdgeS000G014082E2LogP2_exact hBridge19
theorem q11EdgeS000G014082E2LogP4_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082E2LogP4 := by
  have hBridge1 : q11EdgeS000G014082E2LogP4 = N3.frac (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801) (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881) := rfl
  have hBridge2 : q11EdgeS000G014082E2LogP3 = N3.frac (502908128157352610906622370966376788582562002785325767578595236601) (68034184043061261279899531778144509594389405586815222862037539556301561) := rfl
  have hBridge3 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt4 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge8 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge10 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge9.trans hBridge8
  have hInt11 : (68034184043061261279899531778144509594389405586815222862037539556301561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (502908128157352610906622370966376788582562002785325767578595236601 : Int) * (7952363408226169572201 : Int) * (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 : Int) = (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801 : Int) * 68034184043061261279899531778144509594389405586815222862037539556301561 * 408233894554399501110121 := rfl
  have hBridge15 : (q11EdgeS000G014082E2LogP3 * (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801) (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801 : Int) * 27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 = (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801 : Int) * 27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 := rfl
  have hBridge19 : (q11EdgeS000G014082E2LogP3 * (q11EdgeS000G014082E2LogY ^ 2)) = q11EdgeS000G014082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 3 q11EdgeS000G014082E2LogP3 q11EdgeS000G014082E2LogP4 q11EdgeS000G014082E2LogP3_exact hBridge19
theorem q11EdgeS000G014082E2LogP5_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082E2LogP5 := by
  have hBridge1 : q11EdgeS000G014082E2LogP5 = N3.frac (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001) (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601) := rfl
  have hBridge2 : q11EdgeS000G014082E2LogP4 = N3.frac (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801) (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881) := rfl
  have hBridge3 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt4 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge8 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge10 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge9.trans hBridge8
  have hInt11 : (27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3999308196058047885328839570168677560263840019069912982790048422882567536514584547328801 : Int) * (7952363408226169572201 : Int) * (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 : Int) = (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001 : Int) * 27773859914729680064752127933581548147778722759011183885508137013791101415380316717400545198881 * 408233894554399501110121 := rfl
  have hBridge15 : (q11EdgeS000G014082E2LogP4 * (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001) (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001 : Int) * 11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 = (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001 : Int) * 11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 := rfl
  have hBridge19 : (q11EdgeS000G014082E2LogP4 * (q11EdgeS000G014082E2LogY ^ 2)) = q11EdgeS000G014082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 4 q11EdgeS000G014082E2LogP4 q11EdgeS000G014082E2LogP5 q11EdgeS000G014082E2LogP4_exact hBridge19
theorem q11EdgeS000G014082E2LogP6_exact : (q11EdgeS000G014082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082E2LogP6 := by
  have hBridge1 : q11EdgeS000G014082E2LogP6 = N3.frac (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201) (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721) := rfl
  have hBridge2 : q11EdgeS000G014082E2LogP5 = N3.frac (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001) (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601) := rfl
  have hBridge3 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hInt4 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge8 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge10 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge9.trans hBridge8
  have hInt11 : (11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31803952156551031671003245569699836167785686718432379291886260725907361085670711051493795250580408159456261001 : Int) * (7952363408226169572201 : Int) * (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 : Int) = (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201 : Int) * 11338230999798419330836455736570343280392535958367491006725721270315495905891076483520653316574111205238437596226974601 * 408233894554399501110121 := rfl
  have hBridge15 : (q11EdgeS000G014082E2LogP5 * (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201) (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201 : Int) * 4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 = (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201 : Int) * 4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 := rfl
  have hBridge19 : (q11EdgeS000G014082E2LogP5 * (q11EdgeS000G014082E2LogY ^ 2)) = q11EdgeS000G014082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2LogY ^ 2) 5 q11EdgeS000G014082E2LogP5 q11EdgeS000G014082E2LogP6 q11EdgeS000G014082E2LogP5_exact hBridge19
def q11EdgeS000G014082E2LogPositive : QI := ⟨((-988717439249 : Rat) / 549755813888), ((-988717439231 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082E2LogPositive_exact : logPos q11EdgeS000G014082E2LogArgument q11EdgeS000G014082E2LogK = q11EdgeS000G014082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082E2LogArgument q11EdgeS000G014082E2LogK q11EdgeS000G014082E2LogDown q11EdgeS000G014082E2LogUp q11EdgeS000G014082E2LogY q11EdgeS000G014082E2LogH0 q11EdgeS000G014082E2LogP6 q11EdgeS000G014082E2LogPositive
    q11EdgeS000G014082E2LogDown_exact q11EdgeS000G014082E2LogUp_exact q11EdgeS000G014082E2LogY_exact q11EdgeS000G014082E2LogH0_exact q11EdgeS000G014082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2LogDown = N3.frac (364053931795) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082E2LogUp = N3.frac (1456215727181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082E2LogY = N3.frac (89176024851) (638931838739) := rfl
  have hBridge7 : q11EdgeS000G014082E2LogH0 = N3.frac (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132) (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385) := rfl
  have hBridge8 : q11EdgeS000G014082E2LogP6 = N3.frac (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201) (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (364053931795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364053931794 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (638931838739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638931838738 rfl
  have hInt15 : (0 : Int) * 638931838739 ≤ (89176024851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89176024851 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G014082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89176024851 : Int) * (4393899611582609063683410986294319383380777292100678132538848528145069575340063559211041912230991595447296713587246433132 : Int) * (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) = (391830500955289993302449699710228645732495192196066559141236628068789497383649524732123383518713467367980270191626917277640341763332 : Int) * 638931838739 * 4365218934922391442372035458579582162951126343971484037589402689071465923768064446155451526881032814016798474547385221385 := rfl
  have hBridge21 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0) = N3.frac (391830500955289993302449699710228645732495192196066559141236628068789497383649524732123383518713467367980270191626917277640341763332) (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (391830500955289993302449699710228645732495192196066559141236628068789497383649524732123383518713467367980270191626917277640341763332 : Int) * (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) = (783661001910579986604899399420457291464990384392133118282473256137578994767299049464246767037426934735960540383253834555280683526664 : Int) * 1 * 2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) = N3.frac (783661001910579986604899399420457291464990384392133118282473256137578994767299049464246767037426934735960540383253834555280683526664) (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2957391982146627865364917184232655741583215671841165397575575993482185595209194541496367754439678845502899286500162167643668513069556311330489859819334819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89176024851 : Int) * (252916585366732197998683522930375096911275403919861128225732109860445702794258931277543440719431663162794255671226043751367170033201 : Int) * (2957391982146627865364917184232655741583215671841165397575575993482185595209194541496367754439678845502899286500162167643668513069556311330489859819334819 : Int) = (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * 638931838739 * 4628650198405131548231792716032036150365605911034570528509221625161635495482611887521431620318380312247980723960893638605262482068184771036721 := rfl
  have hBridge31 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) = N3.frac (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051) (2957391982146627865364917184232655741583215671841165397575575993482185595209194541496367754439678845502899286500162167643668513069556311330489859819334819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (638931838739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89176024851 : Int) * (89176024851 : Int) * (408233894554399501110121 : Int) = (7952363408226169572201 : Int) * 638931838739 * 638931838739 := rfl
  have hBridge36 : (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) = N3.frac (7952363408226169572201) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G014082E2LogY ^ 2) = (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogY) := pow_two q11EdgeS000G014082E2LogY
  have hBridge38 : (q11EdgeS000G014082E2LogY ^ 2) = N3.frac (7952363408226169572201) (408233894554399501110121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 408233894554399501110121 - (7952363408226169572201 : Int) * 1) * (408233894554399501110121 : Int) = (400281531146173331537920 : Int) * 1 * 408233894554399501110121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2)) = N3.frac (400281531146173331537920) (408233894554399501110121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2957391982146627865364917184232655741583215671841165397575575993482185595209194541496367754439678845502899286500162167643668513069556311330489859819334819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (408233894554399501110121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2899782224367266497994962758224596190519621787319475468217217828947542868987974051190170019939635430184467691070050956042507686693780289105794469598330880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (400281531146173331537920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * 408233894554399501110121 * (2899782224367266497994962758224596190519621787319475468217217828947542868987974051190170019939635430184467691070050956042507686693780289105794469598330880 : Int) = (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * 2957391982146627865364917184232655741583215671841165397575575993482185595209194541496367754439678845502899286500162167643668513069556311330489859819334819 * (400281531146173331537920 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))) = N3.frac (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051) (2899782224367266497994962758224596190519621787319475468217217828947542868987974051190170019939635430184467691070050956042507686693780289105794469598330880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2899782224367266497994962758224596190519621787319475468217217828947542868987974051190170019939635430184467691070050956042507686693780289105794469598330880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * (1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 : Int) = (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * 1 * 2899782224367266497994962758224596190519621787319475468217217828947542868987974051190170019939635430184467691070050956042507686693780289105794469598330880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2)))) = N3.frac (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051) (1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G014082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G014082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G014082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G014082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1456215727181 : Int) * 274877906944 - (364053931795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G014082E2LogUp - q11EdgeS000G014082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1456215727180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (364053931795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1456215727180 : Int) = (1 : Int) * 1099511627776 * (364053931795 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G014082E2LogUp - q11EdgeS000G014082E2LogDown) / q11EdgeS000G014082E2LogDown) = N3.frac (1) (1456215727180) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((783661001910579986604899399420457291464990384392133118282473256137578994767299049464246767037426934735960540383253834555280683526664 : Int) * 1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 - (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * 2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515) * (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 : Int) = (31368502572694456789132418508592168005969979508930764938954042003728000460518008067326350463137392318156905935358659267515685758553577342212805782971699961 : Int) * 2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 * 1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) = N3.frac (31368502572694456789132418508592168005969979508930764938954042003728000460518008067326350463137392318156905935358659267515685758553577342212805782971699961) (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G014082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((31368502572694456789132418508592168005969979508930764938954042003728000460518008067326350463137392318156905935358659267515685758553577342212805782971699961 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880) * (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 : Int) = (-19148226810980469310484779404638168852066926250344645993713839935840480817043659669454275148121786796164726581358568426791781094200677615328572771061810277357804016957527 : Int) * 111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogK : Rat) * L2.hi)) = N3.frac (-19148226810980469310484779404638168852066926250344645993713839935840480817043659669454275148121786796164726581358568426791781094200677615328572771061810277357804016957527) (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22328323127627952034561213238329390667001087762359961105272577282896080091207400194164309153535192812420401221239392361527309187542108226114617415907147776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((783661001910579986604899399420457291464990384392133118282473256137578994767299049464246767037426934735960540383253834555280683526664 : Int) * 1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 + (22554095701893773437392454306123357984911428762062598783126784166583768134316994595734915047828083312801601802337301363210332020106274871078051 : Int) * 2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515) * (22328323127627952034561213238329390667001087762359961105272577282896080091207400194164309153535192812420401221239392361527309187542108226114617415907147776 : Int) = (6273700515233557505444811923590121193822595327721424993662336443265905044434381672002233526176113847104486153106021189015126033697593694661834422623543963 : Int) * 2789077360588262744537882971264359504536689877544802883919584853229142823251310619949154303498883381563148461776571130284072634233515 * 1449891112183633248997481379112298095259810893659737734108608914473771434493987025595085009969817715092233845535025478021253843346890144552897234799165440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) = N3.frac (6273700515233557505444811923590121193822595327721424993662336443265905044434381672002233526176113847104486153106021189015126033697593694661834422623543963) (22328323127627952034561213238329390667001087762359961105272577282896080091207400194164309153535192812420401221239392361527309187542108226114617415907147776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22328323127627952034561213238329390667001087762359961105272577282896080091207400194164309153535192812420401221239392361527309187542108226114617415907147776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1456215727180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6273700515233557505444811923590121193822595327721424993662336443265905044434381672002233526176113847104486153106021189015126033697593694661834422623543963 : Int) * 1456215727180 + (1 : Int) * 22328323127627952034561213238329390667001087762359961105272577282896080091207400194164309153535192812420401221239392361527309187542108226114617415907147776) * (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 : Int) = (31368502576244453101942399379929776593078773322398304786911036924561212270098411581899023550892211494187297085506628261889217874494930695092989821611322631 : Int) * 22328323127627952034561213238329390667001087762359961105272577282896080091207400194164309153535192812420401221239392361527309187542108226114617415907147776 * 1456215727180 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogUp - q11EdgeS000G014082E2LogDown) / q11EdgeS000G014082E2LogDown)) = N3.frac (31368502576244453101942399379929776593078773322398304786911036924561212270098411581899023550892211494187297085506628261889217874494930695092989821611322631) (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G014082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((31368502576244453101942399379929776593078773322398304786911036924561212270098411581899023550892211494187297085506628261889217874494930695092989821611322631 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880) * (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 : Int) = (-19148226810641915279766461827442807918035705622365130850513727475010878458591864837814402188114793485337198983220617826495776023108077342358078150123246521045269755135913 : Int) * 111641615638139760172806066191646953335005438811799805526362886414480400456037000970821545767675964062102006106196961807636545937710541130573087079535738880 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogUp - q11EdgeS000G014082E2LogDown) / q11EdgeS000G014082E2LogDown)) + ((q11EdgeS000G014082E2LogK : Rat) * L2.lo)) = N3.frac (-19148226810641915279766461827442807918035705622365130850513727475010878458591864837814402188114793485337198983220617826495776023108077342358078150123246521045269755135913) (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1977434878498 : Int) * 10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 ≤ (-19148226810980469310484779404638168852066926250344645993713839935840480817043659669454275148121786796164726581358568426791781094200677615328572771061810277357804016957527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3587161188112317950742903317573848189751501956501064078553325916897142937241789293868027674229715548489120508282271419356617860277632545458920472458868938237981174530048 rfl
  have hInt114 : (-19148226810980469310484779404638168852066926250344645993713839935840480817043659669454275148121786796164726581358568426791781094200677615328572771061810277357804016957527 : Int) * 1099511627776 < ((-1977434878498 : Int)+1) * 10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7059812959506906614077011137043361562808678594245835099604755749522878163378194471812432852015016741979286751296143670025224365532470025129485811829131061762018825469951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogK : Rat) * L2.hi))) = N3.frac (-1977434878498) 1099511627776 := root129_rdn_cert (-1977434878498 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1977434878462 : Int)-1) * 10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 < (-19148226810641915279766461827442807918035705622365130850513727475010878458591864837814402188114793485337198983220617826495776023108077342358078150123246521045269755135913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3187159426662724024229734738478653124090807763556982356037596100337970980682943178188472787182480400316517555174626437967668919214518062877029117130410545491361254080511 rfl
  have hInt118 : (-19148226810641915279766461827442807918035705622365130850513727475010878458591864837814402188114793485337198983220617826495776023108077342358078150123246521045269755135913 : Int) * 1099511627776 ≤ (-1977434878462 : Int) * 10646974147619224564819914454617209752560180550746899178158081666420021100619983765680460526244732290468407259578415089381842225810102570588406284288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7459814720956500540590179716138556628469372787189916822120485566082050119937040587491987739062251890151889704403788651414173306595584507711377167157589454508638745919488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogUp - q11EdgeS000G014082E2LogDown) / q11EdgeS000G014082E2LogDown)) + ((q11EdgeS000G014082E2LogK : Rat) * L2.lo))) = N3.frac (-1977434878462) 1099511627776 := root129_rup_cert (-1977434878462 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G014082E2LogPositive.lo = N3.frac (-988717439249) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G014082E2LogPositive.hi = N3.frac (-988717439231) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1977434878498 : Int) * 549755813888 = (-988717439249 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogK : Rat) * L2.hi))) = q11EdgeS000G014082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1977434878462 : Int) * 549755813888 = (-988717439231 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082E2LogY * q11EdgeS000G014082E2LogP6) / ((1 : Rat) - (q11EdgeS000G014082E2LogY ^ 2))))) + ((q11EdgeS000G014082E2LogUp - q11EdgeS000G014082E2LogDown) / q11EdgeS000G014082E2LogDown)) + ((q11EdgeS000G014082E2LogK : Rat) * L2.lo))) = q11EdgeS000G014082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G014082E2LogValue : QI := ⟨((-988717439249 : Rat) / 549755813888), ((-988717439231 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082E2LogValue_exact : logI q11EdgeS000G014082E2LogArgument = q11EdgeS000G014082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082E2LogArgument q11EdgeS000G014082E2LogK q11EdgeS000G014082E2LogPositive q11EdgeS000G014082E2LogValue q11EdgeS000G014082E2LogK_exact q11EdgeS000G014082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2LogArgument = N3.frac (4139837989940780027193966555641928285339121) (25006185125403884629324626977491878025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt7 : (0 : Int) * 25006185125403884629324626977491878025000000 < (4139837989940780027193966555641928285339121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4139837989940780027193966555641928285339120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082E2LogPositive.lo = N3.frac (-988717439249) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G014082E2LogPositive.hi = N3.frac (-988717439231) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G014082E2LogValue.lo = N3.frac (-988717439249) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G014082E2LogValue.hi = N3.frac (-988717439231) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-988717439249 : Int) * 549755813888 = (-988717439249 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G014082E2LogPositive.lo = q11EdgeS000G014082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-988717439231 : Int) * 549755813888 = (-988717439231 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G014082E2LogPositive.hi = q11EdgeS000G014082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082E2AtanMagnitude : Rat := ((2030670156583052950489 : Rat) / 127344827550000000000)
def q11EdgeS000G014082E2AtanReduced : Rat := ((127344827550000000000 : Rat) / 2030670156583052950489)
def q11EdgeS000G014082E2AtanRatio : Rat := ((127344827550000000000 : Rat) / 2030670156583052950489)
def q11EdgeS000G014082E2AtanDown : Rat := ((8416893 : Rat) / 134217728)
def q11EdgeS000G014082E2AtanUp : Rat := ((68951187457 : Rat) / 1099511627776)
def q11EdgeS000G014082E2AtanIndex : Nat := 0
theorem q11EdgeS000G014082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082E2AtanArgument = q11EdgeS000G014082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082E2AtanArgument = N3.frac (2030670156583052950489) (127344827550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (0 : Int) * 127344827550000000000 ≤ (2030670156583052950489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030670156583052950489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082E2AtanMagnitude = N3.frac (2030670156583052950489) (127344827550000000000) := rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2030670156583052950489 : Int) * 127344827550000000000 = (2030670156583052950489 : Int) * 127344827550000000000 := rfl
  have hBridge11 : q11EdgeS000G014082E2AtanArgument = q11EdgeS000G014082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082E2AtanMagnitude = q11EdgeS000G014082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G014082E2AtanMagnitude = N3.frac (2030670156583052950489) (127344827550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt5 : (1 : Int) * 127344827550000000000 < (2030670156583052950489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903325329033052950488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127344827550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127344827550000000000 * (2030670156583052950489 : Int) = (127344827550000000000 : Int) * 1 * (2030670156583052950489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082E2AtanMagnitude) = N3.frac (127344827550000000000) (2030670156583052950489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082E2AtanReduced = N3.frac (127344827550000000000) (2030670156583052950489) := rfl
  have hInt14 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127344827550000000000 : Int) * 2030670156583052950489 = (127344827550000000000 : Int) * 2030670156583052950489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082E2AtanMagnitude) = q11EdgeS000G014082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082E2AtanIndex_exact : atIdx q11EdgeS000G014082E2AtanReduced = q11EdgeS000G014082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G014082E2AtanReduced = N3.frac (127344827550000000000) (2030670156583052950489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2030670156583052950489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2030670156583052950488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127344827550000000000 : Int) * 8 < (1 : Int) * 2030670156583052950489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011911536183052950488 rfl
  have hBridge13 : q11EdgeS000G014082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082E2AtanIndex]
theorem q11EdgeS000G014082E2AtanRatio_exact : (q11EdgeS000G014082E2AtanReduced - (q11EdgeS000G014082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082E2AtanReduced * ((q11EdgeS000G014082E2AtanIndex : Rat) / 4)) = q11EdgeS000G014082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G014082E2AtanReduced = N3.frac (127344827550000000000) (2030670156583052950489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127344827550000000000 : Int) * 1 - (0 : Int) * 2030670156583052950489) * (2030670156583052950489 : Int) = (127344827550000000000 : Int) * 2030670156583052950489 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082E2AtanReduced - ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (127344827550000000000) (2030670156583052950489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127344827550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2030670156583052950489 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082E2AtanReduced * ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082E2AtanReduced * ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127344827550000000000 : Int) * 1 * (2030670156583052950489 : Int) = (127344827550000000000 : Int) * 2030670156583052950489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082E2AtanReduced - ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082E2AtanReduced * ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127344827550000000000) (2030670156583052950489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082E2AtanRatio = N3.frac (127344827550000000000) (2030670156583052950489) := rfl
  have hInt35 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2030670156583052950489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127344827550000000000 : Int) * 2030670156583052950489 = (127344827550000000000 : Int) * 2030670156583052950489 := rfl
  have hBridge38 : ((q11EdgeS000G014082E2AtanReduced - ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082E2AtanReduced * ((q11EdgeS000G014082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082E2AtanDown_exact : rdn q11EdgeS000G014082E2AtanRatio = q11EdgeS000G014082E2AtanDown := by
  have hBridge1 : q11EdgeS000G014082E2AtanRatio = N3.frac (127344827550000000000) (2030670156583052950489) := rfl
  have hInt2 : 0 < (2030670156583052950489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68951187456 : Int) * 2030670156583052950489 ≤ (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491553606859074134016 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 < ((68951187456 : Int)+1) * 2030670156583052950489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539116549723978816472 rfl
  have hBridge5 : (rdn q11EdgeS000G014082E2AtanRatio) = N3.frac (68951187456) 1099511627776 := root129_rdn_cert (68951187456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68951187456 : Int) * 134217728 = (8416893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082E2AtanRatio) = q11EdgeS000G014082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082E2AtanUp_exact : rup q11EdgeS000G014082E2AtanRatio = q11EdgeS000G014082E2AtanUp := by
  have hBridge1 : q11EdgeS000G014082E2AtanRatio = N3.frac (127344827550000000000) (2030670156583052950489) := rfl
  have hInt2 : 0 < (2030670156583052950489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68951187457 : Int)-1) * 2030670156583052950489 < (127344827550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491553606859074134015 rfl
  have hInt4 : (127344827550000000000 : Int) * 1099511627776 ≤ (68951187457 : Int) * 2030670156583052950489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539116549723978816473 rfl
  have hBridge5 : (rup q11EdgeS000G014082E2AtanRatio) = N3.frac (68951187457) 1099511627776 := root129_rup_cert (68951187457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082E2AtanUp = N3.frac (68951187457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68951187457 : Int) * 1099511627776 = (68951187457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082E2AtanRatio) = q11EdgeS000G014082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082E2AtanH0 : Rat := ((729442761729459336371576049833489413382932492282821589069179314139549327847453265893 : Rat) / (385 * 2 ^ 270))
def q11EdgeS000G014082E2AtanH1 : Rat := ((40449830406790060387460301584757173457331623429321241653285088864009 : Rat) / (1155 * 2 ^ 216))
def q11EdgeS000G014082E2AtanH2 : Rat := ((448881897336492963762803212580577776572387745659733 : Rat) / (385 * 2 ^ 162))
def q11EdgeS000G014082E2AtanH3 : Rat := ((3558820505830794987477509971128375 : Rat) / (77 * 2 ^ 108))
def q11EdgeS000G014082E2AtanH4 : Rat := ((197520786814340783 : Rat) / 1783425452438716416)
def q11EdgeS000G014082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082E2AtanP1 : Rat := ((70844087773449 : Rat) / 18014398509481984)
def q11EdgeS000G014082E2AtanP2 : Rat := ((5018884772452146090349355601 : Rat) / (1 * 2 ^ 108))
def q11EdgeS000G014082E2AtanP3 : Rat := ((355558313344426449329759550025800027237849 : Rat) / (1 * 2 ^ 162))
def q11EdgeS000G014082E2AtanP4 : Rat := ((25189204359152030239351870058761823582145549515950071201 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G014082E2AtanP5 : Rat := ((1784506204563110598885053342652082287211444644357667859381905107342249 : Rat) / (1 * 2 ^ 270))
def q11EdgeS000G014082E2AtanP6 : Rat := ((126421714188333343671168151603530551107276964741963329680949299821373750300418146801 : Rat) / (1 * 2 ^ 324))
theorem q11EdgeS000G014082E2AtanH6_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 6 0 = q11EdgeS000G014082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082E2AtanH5_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 5 1 = q11EdgeS000G014082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-70844087773449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18014398509481984 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH6)) = q11EdgeS000G014082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E2AtanDown ^ 2) 5 0 q11EdgeS000G014082E2AtanH6 q11EdgeS000G014082E2AtanH5 q11EdgeS000G014082E2AtanH6_exact hBridge33
theorem q11EdgeS000G014082E2AtanH4_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 4 2 = q11EdgeS000G014082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH4 = N3.frac (197520786814340783) (1783425452438716416) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198158383604301824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-70844087773449 : Int) * (1 : Int) * (198158383604301824 : Int) = (-70844087773449 : Int) * 18014398509481984 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH5) = N3.frac (-70844087773449) (198158383604301824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198158383604301824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 198158383604301824 + (-70844087773449 : Int) * 9) * (1783425452438716416 : Int) = (197520786814340783 : Int) * 9 * 198158383604301824 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH5)) = N3.frac (197520786814340783) (1783425452438716416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (197520786814340783 : Int) * 1783425452438716416 = (197520786814340783 : Int) * 1783425452438716416 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH5)) = q11EdgeS000G014082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E2AtanDown ^ 2) 4 1 q11EdgeS000G014082E2AtanH5 q11EdgeS000G014082E2AtanH4 q11EdgeS000G014082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7316ff08e09697e2 : q11EdgeS000G014082E2AtanH3 = N3.frac (3558820505830794987477509971128375) (((77 * 2 ^ 108 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanH3_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 3 3 = q11EdgeS000G014082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH3 = N3.frac (3558820505830794987477509971128375) (((77 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_7316ff08e09697e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E2AtanH4 = N3.frac (197520786814340783) (1783425452438716416) := rfl
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1783425452438716416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-70844087773449 : Int) * (197520786814340783 : Int) * (((11 * 2 ^ 108 : Nat) : Int) : Int) = (-1554797773128429591029465030063 : Int) * 18014398509481984 * 1783425452438716416 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH4) = N3.frac (-1554797773128429591029465030063) (((11 * 2 ^ 108 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 108 : Nat) : Int) + (-1554797773128429591029465030063 : Int) * 7) * (((77 * 2 ^ 108 : Nat) : Int) : Int) = (3558820505830794987477509971128375 : Int) * 7 * ((11 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH4)) = N3.frac (3558820505830794987477509971128375) (((77 * 2 ^ 108 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3558820505830794987477509971128375 : Int) * ((77 * 2 ^ 108 : Nat) : Int) = (3558820505830794987477509971128375 : Int) * ((77 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH4)) = q11EdgeS000G014082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E2AtanDown ^ 2) 3 2 q11EdgeS000G014082E2AtanH4 q11EdgeS000G014082E2AtanH3 q11EdgeS000G014082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04a6396bb81b126f : q11EdgeS000G014082E2AtanH2 = N3.frac (448881897336492963762803212580577776572387745659733) (((385 * 2 ^ 162 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanH2_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 2 4 = q11EdgeS000G014082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH2 = N3.frac (448881897336492963762803212580577776572387745659733) (((385 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_04a6396bb81b126f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E2AtanH3 = N3.frac (3558820505830794987477509971128375) (((77 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_7316ff08e09697e2
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((77 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-70844087773449 : Int) * (3558820505830794987477509971128375 : Int) * (((77 * 2 ^ 162 : Nat) : Int) : Int) = (-252121392285027008786343179207478696327895515375 : Int) * 18014398509481984 * ((77 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH3) = N3.frac (-252121392285027008786343179207478696327895515375) (((77 * 2 ^ 162 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 162 : Nat) : Int) + (-252121392285027008786343179207478696327895515375 : Int) * 5) * (((385 * 2 ^ 162 : Nat) : Int) : Int) = (448881897336492963762803212580577776572387745659733 : Int) * 5 * ((77 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH3)) = N3.frac (448881897336492963762803212580577776572387745659733) (((385 * 2 ^ 162 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (448881897336492963762803212580577776572387745659733 : Int) * ((385 * 2 ^ 162 : Nat) : Int) = (448881897336492963762803212580577776572387745659733 : Int) * ((385 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH3)) = q11EdgeS000G014082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E2AtanDown ^ 2) 2 3 q11EdgeS000G014082E2AtanH3 q11EdgeS000G014082E2AtanH2 q11EdgeS000G014082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ebeb34e65bbf7dae : q11EdgeS000G014082E2AtanH1 = N3.frac (40449830406790060387460301584757173457331623429321241653285088864009) (((1155 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanH1_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 1 5 = q11EdgeS000G014082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH1 = N3.frac (40449830406790060387460301584757173457331623429321241653285088864009) (((1155 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ebeb34e65bbf7dae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E2AtanH2 = N3.frac (448881897336492963762803212580577776572387745659733) (((385 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_04a6396bb81b126f
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((385 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-70844087773449 : Int) * (448881897336492963762803212580577776572387745659733 : Int) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (-31800628534818830412713024485314328480996099963388726541545829117 : Int) * 18014398509481984 * ((385 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH2) = N3.frac (-31800628534818830412713024485314328480996099963388726541545829117) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 216 : Nat) : Int) + (-31800628534818830412713024485314328480996099963388726541545829117 : Int) * 3) * (((1155 * 2 ^ 216 : Nat) : Int) : Int) = (40449830406790060387460301584757173457331623429321241653285088864009 : Int) * 3 * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH2)) = N3.frac (40449830406790060387460301584757173457331623429321241653285088864009) (((1155 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (40449830406790060387460301584757173457331623429321241653285088864009 : Int) * ((1155 * 2 ^ 216 : Nat) : Int) = (40449830406790060387460301584757173457331623429321241653285088864009 : Int) * ((1155 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH2)) = q11EdgeS000G014082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E2AtanDown ^ 2) 1 4 q11EdgeS000G014082E2AtanH2 q11EdgeS000G014082E2AtanH1 q11EdgeS000G014082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_608cfc7db60f599e : q11EdgeS000G014082E2AtanH0 = N3.frac (729442761729459336371576049833489413382932492282821589069179314139549327847453265893) (((385 * 2 ^ 270 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanH0_exact : hsum (-q11EdgeS000G014082E2AtanDown ^ 2) 0 6 = q11EdgeS000G014082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt2 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge6 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge8 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (-70844087773449) (18014398509481984) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (70844087773449) (18014398509481984))
  have hBridge10 : q11EdgeS000G014082E2AtanH0 = N3.frac (729442761729459336371576049833489413382932492282821589069179314139549327847453265893) (((385 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_608cfc7db60f599e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082E2AtanH1 = N3.frac (40449830406790060387460301584757173457331623429321241653285088864009) (((1155 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ebeb34e65bbf7dae
  have hInt20 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((1155 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-70844087773449 : Int) * (40449830406790060387460301584757173457331623429321241653285088864009 : Int) * (((385 * 2 ^ 270 : Nat) : Int) : Int) = (-955210445253253769041952243712519290238047790492586401472812568925427820520632347 : Int) * 18014398509481984 * ((1155 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH1) = N3.frac (-955210445253253769041952243712519290238047790492586401472812568925427820520632347) (((385 * 2 ^ 270 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 270 : Nat) : Int) + (-955210445253253769041952243712519290238047790492586401472812568925427820520632347 : Int) * 1) * (((385 * 2 ^ 270 : Nat) : Int) : Int) = (729442761729459336371576049833489413382932492282821589069179314139549327847453265893 : Int) * 1 * ((385 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH1)) = N3.frac (729442761729459336371576049833489413382932492282821589069179314139549327847453265893) (((385 * 2 ^ 270 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (729442761729459336371576049833489413382932492282821589069179314139549327847453265893 : Int) * ((385 * 2 ^ 270 : Nat) : Int) = (729442761729459336371576049833489413382932492282821589069179314139549327847453265893 : Int) * ((385 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082E2AtanDown ^ 2)) * q11EdgeS000G014082E2AtanH1)) = q11EdgeS000G014082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082E2AtanDown ^ 2) 0 5 q11EdgeS000G014082E2AtanH1 q11EdgeS000G014082E2AtanH0 q11EdgeS000G014082E2AtanH1_exact hBridge33
theorem q11EdgeS000G014082E2AtanP0_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082E2AtanP1_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP1 = N3.frac (70844087773449) (18014398509481984) := rfl
  have hBridge2 : q11EdgeS000G014082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge10 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (70844087773449 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 1 * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS000G014082E2AtanP0 * (q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70844087773449 : Int) * 18014398509481984 = (70844087773449 : Int) * 18014398509481984 := rfl
  have hBridge19 : (q11EdgeS000G014082E2AtanP0 * (q11EdgeS000G014082E2AtanDown ^ 2)) = q11EdgeS000G014082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2AtanDown ^ 2) 0 q11EdgeS000G014082E2AtanP0 q11EdgeS000G014082E2AtanP1 q11EdgeS000G014082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4d6c30e70ce286a : q11EdgeS000G014082E2AtanP2 = N3.frac (5018884772452146090349355601) (((1 * 2 ^ 108 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanP2_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP2 = N3.frac (5018884772452146090349355601) (((1 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_c4d6c30e70ce286a
  have hBridge2 : q11EdgeS000G014082E2AtanP1 = N3.frac (70844087773449) (18014398509481984) := rfl
  have hBridge3 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge10 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70844087773449 : Int) * (70844087773449 : Int) * (((1 * 2 ^ 108 : Nat) : Int) : Int) = (5018884772452146090349355601 : Int) * 18014398509481984 * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS000G014082E2AtanP1 * (q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (5018884772452146090349355601) (((1 * 2 ^ 108 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5018884772452146090349355601 : Int) * ((1 * 2 ^ 108 : Nat) : Int) = (5018884772452146090349355601 : Int) * ((1 * 2 ^ 108 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E2AtanP1 * (q11EdgeS000G014082E2AtanDown ^ 2)) = q11EdgeS000G014082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2AtanDown ^ 2) 1 q11EdgeS000G014082E2AtanP1 q11EdgeS000G014082E2AtanP2 q11EdgeS000G014082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb1bf05862a131f9 : q11EdgeS000G014082E2AtanP3 = N3.frac (355558313344426449329759550025800027237849) (((1 * 2 ^ 162 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanP3_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP3 = N3.frac (355558313344426449329759550025800027237849) (((1 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_cb1bf05862a131f9
  have hBridge2 : q11EdgeS000G014082E2AtanP2 = N3.frac (5018884772452146090349355601) (((1 * 2 ^ 108 : Nat) : Int)) := root158SharedFracBridge_c4d6c30e70ce286a
  have hBridge3 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge10 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 108 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 108 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5018884772452146090349355601 : Int) * (70844087773449 : Int) * (((1 * 2 ^ 162 : Nat) : Int) : Int) = (355558313344426449329759550025800027237849 : Int) * ((1 * 2 ^ 108 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS000G014082E2AtanP2 * (q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (355558313344426449329759550025800027237849) (((1 * 2 ^ 162 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355558313344426449329759550025800027237849 : Int) * ((1 * 2 ^ 162 : Nat) : Int) = (355558313344426449329759550025800027237849 : Int) * ((1 * 2 ^ 162 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E2AtanP2 * (q11EdgeS000G014082E2AtanDown ^ 2)) = q11EdgeS000G014082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2AtanDown ^ 2) 2 q11EdgeS000G014082E2AtanP2 q11EdgeS000G014082E2AtanP3 q11EdgeS000G014082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37cae97a57905bdb : q11EdgeS000G014082E2AtanP4 = N3.frac (25189204359152030239351870058761823582145549515950071201) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanP4_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP4 = N3.frac (25189204359152030239351870058761823582145549515950071201) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_37cae97a57905bdb
  have hBridge2 : q11EdgeS000G014082E2AtanP3 = N3.frac (355558313344426449329759550025800027237849) (((1 * 2 ^ 162 : Nat) : Int)) := root158SharedFracBridge_cb1bf05862a131f9
  have hBridge3 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge10 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 162 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 162 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355558313344426449329759550025800027237849 : Int) * (70844087773449 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (25189204359152030239351870058761823582145549515950071201 : Int) * ((1 * 2 ^ 162 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS000G014082E2AtanP3 * (q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (25189204359152030239351870058761823582145549515950071201) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25189204359152030239351870058761823582145549515950071201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (25189204359152030239351870058761823582145549515950071201 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E2AtanP3 * (q11EdgeS000G014082E2AtanDown ^ 2)) = q11EdgeS000G014082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2AtanDown ^ 2) 3 q11EdgeS000G014082E2AtanP3 q11EdgeS000G014082E2AtanP4 q11EdgeS000G014082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30635337040bfc0e : q11EdgeS000G014082E2AtanP5 = N3.frac (1784506204563110598885053342652082287211444644357667859381905107342249) (((1 * 2 ^ 270 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanP5_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP5 = N3.frac (1784506204563110598885053342652082287211444644357667859381905107342249) (((1 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_30635337040bfc0e
  have hBridge2 : q11EdgeS000G014082E2AtanP4 = N3.frac (25189204359152030239351870058761823582145549515950071201) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_37cae97a57905bdb
  have hBridge3 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge10 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25189204359152030239351870058761823582145549515950071201 : Int) * (70844087773449 : Int) * (((1 * 2 ^ 270 : Nat) : Int) : Int) = (1784506204563110598885053342652082287211444644357667859381905107342249 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS000G014082E2AtanP4 * (q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (1784506204563110598885053342652082287211444644357667859381905107342249) (((1 * 2 ^ 270 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1784506204563110598885053342652082287211444644357667859381905107342249 : Int) * ((1 * 2 ^ 270 : Nat) : Int) = (1784506204563110598885053342652082287211444644357667859381905107342249 : Int) * ((1 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E2AtanP4 * (q11EdgeS000G014082E2AtanDown ^ 2)) = q11EdgeS000G014082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2AtanDown ^ 2) 4 q11EdgeS000G014082E2AtanP4 q11EdgeS000G014082E2AtanP5 q11EdgeS000G014082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_99ae9f0156c4ccbc : q11EdgeS000G014082E2AtanP6 = N3.frac (126421714188333343671168151603530551107276964741963329680949299821373750300418146801) (((1 * 2 ^ 324 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanP6_exact : (q11EdgeS000G014082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G014082E2AtanP6 = N3.frac (126421714188333343671168151603530551107276964741963329680949299821373750300418146801) (((1 * 2 ^ 324 : Nat) : Int)) := root158SharedFracBridge_99ae9f0156c4ccbc
  have hBridge2 : q11EdgeS000G014082E2AtanP5 = N3.frac (1784506204563110598885053342652082287211444644357667859381905107342249) (((1 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_30635337040bfc0e
  have hBridge3 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hInt4 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8416893 : Int) * (8416893 : Int) * (18014398509481984 : Int) = (70844087773449 : Int) * 134217728 * 134217728 := rfl
  have hBridge8 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) = N3.frac (70844087773449) (18014398509481984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082E2AtanDown ^ 2) = (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanDown) := pow_two q11EdgeS000G014082E2AtanDown
  have hBridge10 : (q11EdgeS000G014082E2AtanDown ^ 2) = N3.frac (70844087773449) (18014398509481984) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (18014398509481984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1784506204563110598885053342652082287211444644357667859381905107342249 : Int) * (70844087773449 : Int) * (((1 * 2 ^ 324 : Nat) : Int) : Int) = (126421714188333343671168151603530551107276964741963329680949299821373750300418146801 : Int) * ((1 * 2 ^ 270 : Nat) : Int) * 18014398509481984 := rfl
  have hBridge15 : (q11EdgeS000G014082E2AtanP5 * (q11EdgeS000G014082E2AtanDown ^ 2)) = N3.frac (126421714188333343671168151603530551107276964741963329680949299821373750300418146801) (((1 * 2 ^ 324 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126421714188333343671168151603530551107276964741963329680949299821373750300418146801 : Int) * ((1 * 2 ^ 324 : Nat) : Int) = (126421714188333343671168151603530551107276964741963329680949299821373750300418146801 : Int) * ((1 * 2 ^ 324 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082E2AtanP5 * (q11EdgeS000G014082E2AtanDown ^ 2)) = q11EdgeS000G014082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082E2AtanDown ^ 2) 5 q11EdgeS000G014082E2AtanP5 q11EdgeS000G014082E2AtanP6 q11EdgeS000G014082E2AtanP5_exact hBridge19
def q11EdgeS000G014082E2AtanSeries : QI := ⟨((1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Rat) / (5005 * 2 ^ 351)), ((1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Rat) / (5005 * 2 ^ 351))⟩
def q11EdgeS000G014082E2AtanShifted : QI := ⟨((1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Rat) / (5005 * 2 ^ 351)), ((1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Rat) / (5005 * 2 ^ 351))⟩
def q11EdgeS000G014082E2AtanPositive : QI := ⟨((660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479 : Rat) / (95462799072265625 * 2 ^ 351)), ((660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553 : Rat) / (95462799072265625 * 2 ^ 351))⟩
def q11EdgeS000G014082E2AtanValue : QI := ⟨((1658247812705 : Rat) / 1099511627776), ((1658247812707 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5449a808ccc99014 : q11EdgeS000G014082E2AtanSeries.lo = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a56fdd04d2a84989 : q11EdgeS000G014082E2AtanSeries.hi = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanSeries_exact : atser q11EdgeS000G014082E2AtanRatio = q11EdgeS000G014082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082E2AtanRatio q11EdgeS000G014082E2AtanDown q11EdgeS000G014082E2AtanUp q11EdgeS000G014082E2AtanH0 q11EdgeS000G014082E2AtanP6 q11EdgeS000G014082E2AtanSeries
    q11EdgeS000G014082E2AtanDown_exact q11EdgeS000G014082E2AtanUp_exact q11EdgeS000G014082E2AtanH0_exact q11EdgeS000G014082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2AtanDown = N3.frac (8416893) (134217728) := rfl
  have hBridge5 : q11EdgeS000G014082E2AtanUp = N3.frac (68951187457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082E2AtanH0 = N3.frac (729442761729459336371576049833489413382932492282821589069179314139549327847453265893) (((385 * 2 ^ 270 : Nat) : Int)) := root158SharedFracBridge_608cfc7db60f599e
  have hBridge7 : q11EdgeS000G014082E2AtanP6 = N3.frac (126421714188333343671168151603530551107276964741963329680949299821373750300418146801) (((1 * 2 ^ 324 : Nat) : Int)) := root158SharedFracBridge_99ae9f0156c4ccbc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (134217728 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134217727 rfl
  have hInt10 : (0 : Int) * 134217728 ≤ (8416893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8416893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 270 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 270 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 297 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 297 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8416893 : Int) * (729442761729459336371576049833489413382932492282821589069179314139549327847453265893 : Int) * (((385 * 2 ^ 297 : Nat) : Int) : Int) = (6139641675101354182090563852811148209076910813767835053285251884925973760713934461521930449 : Int) * 134217728 * ((385 * 2 ^ 270 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanH0) = N3.frac (6139641675101354182090563852811148209076910813767835053285251884925973760713934461521930449) (((385 * 2 ^ 297 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 324 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 324 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8416893 : Int) * (126421714188333343671168151603530551107276964741963329680949299821373750300418146801 : Int) * (((1 * 2 ^ 351 : Nat) : Int) : Int) = (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293 : Int) * 134217728 * ((1 * 2 ^ 324 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) = N3.frac (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293) (((1 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293 : Int) * 1 * (((13 * 2 ^ 351 : Nat) : Int) : Int) = (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293 : Int) * ((1 * 2 ^ 351 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) / (13 : Rat)) = N3.frac (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293) (((13 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 297 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 297 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6139641675101354182090563852811148209076910813767835053285251884925973760713934461521930449 : Int) * ((13 * 2 ^ 351 : Nat) : Int) - (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293 : Int) * ((385 * 2 ^ 297 : Nat) : Int)) * (((5005 * 2 ^ 351 : Nat) : Int) : Int) = (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * ((385 * 2 ^ 297 : Nat) : Int) * ((13 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanH0) - ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) / (13 : Rat))) = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 297 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 297 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6139641675101354182090563852811148209076910813767835053285251884925973760713934461521930449 : Int) * ((13 * 2 ^ 351 : Nat) : Int) + (1064078041199783602012449517054695070900981733597877955848274395021421969287337396882309293 : Int) * ((385 * 2 ^ 297 : Nat) : Int)) * (((5005 * 2 ^ 351 : Nat) : Int) : Int) = (1437825373929091390983293709789652141887747927605099169968364528314706023339113078838686423228901126353978413 : Int) * ((385 * 2 ^ 297 : Nat) : Int) * ((13 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanH0) + ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) / (13 : Rat))) = N3.frac (1437825373929091390983293709789652141887747927605099169968364528314706023339113078838686423228901126353978413) (((5005 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68951187457 : Int) * 134217728 - (8416893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 134217728 := rfl
  have hBridge43 : (q11EdgeS000G014082E2AtanUp - q11EdgeS000G014082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1437825373929091390983293709789652141887747927605099169968364528314706023339113078838686423228901126353978413 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 351 : Nat) : Int)) * (((5005 * 2 ^ 351 : Nat) : Int) : Int) = (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanH0) + ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G014082E2AtanUp - q11EdgeS000G014082E2AtanDown)) = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082E2AtanSeries.lo = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_5449a808ccc99014
  have hBridge52 : q11EdgeS000G014082E2AtanSeries.hi = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_a56fdd04d2a84989
  have hInt53 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) = (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanH0) - ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) / (13 : Rat))) = q11EdgeS000G014082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) = (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanH0) + ((q11EdgeS000G014082E2AtanDown * q11EdgeS000G014082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G014082E2AtanUp - q11EdgeS000G014082E2AtanDown)) = q11EdgeS000G014082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f7eebc6f98238cc9 : q11EdgeS000G014082E2AtanShifted.lo = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97f5b61acdb2450d : q11EdgeS000G014082E2AtanShifted.hi = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanShifted_exact : atanS q11EdgeS000G014082E2AtanReduced = q11EdgeS000G014082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082E2AtanReduced q11EdgeS000G014082E2AtanRatio q11EdgeS000G014082E2AtanIndex q11EdgeS000G014082E2AtanSeries q11EdgeS000G014082E2AtanShifted
    q11EdgeS000G014082E2AtanIndex_exact q11EdgeS000G014082E2AtanRatio_exact q11EdgeS000G014082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2AtanSeries.lo = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_5449a808ccc99014
  have hBridge5 : q11EdgeS000G014082E2AtanSeries.hi = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_a56fdd04d2a84989
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) + (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * 1) * (((5005 * 2 ^ 351 : Nat) : Int) : Int) = (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * 1 * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082E2AtanSeries.lo) = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) + (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * 1) * (((5005 * 2 ^ 351 : Nat) : Int) : Int) = (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * 1 * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082E2AtanSeries.hi) = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082E2AtanShifted.lo = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_f7eebc6f98238cc9
  have hBridge17 : q11EdgeS000G014082E2AtanShifted.hi = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_97f5b61acdb2450d
  have hInt18 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) = (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082E2AtanSeries.lo) = q11EdgeS000G014082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) = (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082E2AtanSeries.hi) = q11EdgeS000G014082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c406053a9ac4bd47 : q11EdgeS000G014082E2AtanPositive.lo = N3.frac (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95b4c34e09f3ce88 : q11EdgeS000G014082E2AtanPositive.hi = N3.frac (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := by simp only [q11EdgeS000G014082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082E2AtanPositive_exact : atanP q11EdgeS000G014082E2AtanMagnitude = q11EdgeS000G014082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082E2AtanMagnitude q11EdgeS000G014082E2AtanReduced q11EdgeS000G014082E2AtanShifted q11EdgeS000G014082E2AtanPositive
    q11EdgeS000G014082E2AtanReduced_exact q11EdgeS000G014082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2AtanMagnitude = N3.frac (2030670156583052950489) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (1 : Int) * 127344827550000000000 < (2030670156583052950489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903325329033052950488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082E2AtanShifted.lo = N3.frac (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_f7eebc6f98238cc9
  have hBridge24 : q11EdgeS000G014082E2AtanShifted.hi = N3.frac (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653) (((5005 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_97f5b61acdb2450d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) - (1437825373949971498629356512450564414620909272006635373355854854708426615618703332212772567668090433473348653 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) = (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479 : Int) * 100000000000000000000 * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082E2AtanShifted.hi) = N3.frac (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 351 : Nat) : Int) - (1437825373929090571643201985956278592301619795489894576212429657948680020167828912343770071979105526975822803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) = (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553 : Int) * 200000000000000000000 * ((5005 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082E2AtanShifted.lo) = N3.frac (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082E2AtanPositive.lo = N3.frac (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_c406053a9ac4bd47
  have hBridge46 : q11EdgeS000G014082E2AtanPositive.hi = N3.frac (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_95b4c34e09f3ce88
  have hInt47 : (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479 : Int) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) = (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479 : Int) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082E2AtanShifted.hi) = q11EdgeS000G014082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 351 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553 : Int) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) = (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553 : Int) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082E2AtanShifted.lo) = q11EdgeS000G014082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082E2AtanValue_exact : atanI q11EdgeS000G014082E2AtanArgument = q11EdgeS000G014082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082E2AtanArgument q11EdgeS000G014082E2AtanMagnitude q11EdgeS000G014082E2AtanPositive q11EdgeS000G014082E2AtanValue
    q11EdgeS000G014082E2AtanMagnitude_exact q11EdgeS000G014082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2AtanArgument = N3.frac (2030670156583052950489) (127344827550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127344827550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127344827549999999999 rfl
  have hInt7 : (0 : Int) * 127344827550000000000 ≤ (2030670156583052950489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030670156583052950489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082E2AtanPositive.lo = N3.frac (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_c406053a9ac4bd47
  have hBridge10 : q11EdgeS000G014082E2AtanPositive.hi = N3.frac (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553) (((95462799072265625 * 2 ^ 351 : Nat) : Int)) := root158SharedFracBridge_95b4c34e09f3ce88
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 351) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1658247812705 : Int) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) ≤ (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7094841123378868751357205406424988374559136266303268564841233334222606129118291576695605480683926288882541924102076104704 rfl
  have hInt13 : (660407883322313826101450872885299593445262921238905603239327943900640749351506214890462208281084198370426191028921387025479 : Int) * 1099511627776 < ((1658247812705 : Int)+1) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 430792753978180118508017740462522808969145383798517861207598042069049984310596768252651732559331449275917458075897923895295 rfl
  have hBridge14 : (rdn q11EdgeS000G014082E2AtanPositive.lo) = N3.frac (1658247812705) 1099511627776 := root129_rdn_cert (1658247812705 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 351) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 351 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1658247812707 : Int)-1) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) < (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7112026337811769322592898607089792834607975459498150155564546512742150264417473897885418904596466636431696980708192944127 rfl
  have hInt17 : (660407883322712098179029305583064732099502786777056586068046001046095519739040179834926281188288131535812968498235233434553 : Int) * 1099511627776 ≤ (1658247812707 : Int) * ((95462799072265625 * 2 ^ 351 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 430775568763747217936782047261858004509096544605322979616874728890530440175297585931461919135418908928368303019291807055872 rfl
  have hBridge18 : (rup q11EdgeS000G014082E2AtanPositive.hi) = N3.frac (1658247812707) 1099511627776 := root129_rup_cert (1658247812707 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082E2AtanValue.lo = N3.frac (1658247812705) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082E2AtanValue.hi = N3.frac (1658247812707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658247812705 : Int) * 1099511627776 = (1658247812705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082E2AtanPositive.lo) = q11EdgeS000G014082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658247812707 : Int) * 1099511627776 = (1658247812707 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082E2AtanPositive.hi) = q11EdgeS000G014082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082E2 : EV := ⟨⟨((-201441840919 : Rat) / 274877906944), ((-805767363667 : Rat) / 1099511627776)⟩, ⟨((-988717439249 : Rat) / 1099511627776), ((-988717439231 : Rat) / 1099511627776)⟩, ⟨((1658247812705 : Rat) / 1099511627776), ((1658247812707 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082E2AtU_exact : edge q11EdgeS000G014082E2U q11EdgeS000G014082Y = q11EdgeS000G014082E2 := by
  refine q11Edge082_exact q11EdgeS000G014082E2U q11EdgeS000G014082Y q11EdgeS000G014082E2LogArgument q11EdgeS000G014082E2AtanArgument q11EdgeS000G014082E2LogValue q11EdgeS000G014082E2AtanValue q11EdgeS000G014082E2
    q11EdgeS000G014082E2LogArgument_exact q11EdgeS000G014082E2AtanArgument_exact q11EdgeS000G014082E2LogValue_exact q11EdgeS000G014082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082E2U = N3.frac (2030670156583052950489) (5000618474289343805000) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (5000618474289343805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000618474289343804999 rfl
  have hInt18 : (0 : Int) * 5000618474289343805000 ≤ (2030670156583052950489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030670156583052950489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082E2LogValue.lo = N3.frac (-988717439249) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G014082E2LogValue.hi = N3.frac (-988717439231) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-988717439249 : Int) * (1099511627776 : Int) = (-988717439249 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) = N3.frac (-988717439249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-988717439231 : Int) * (1099511627776 : Int) = (-988717439231 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) = N3.frac (-988717439231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082E2AtanValue.lo = N3.frac (1658247812705) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082E2AtanValue.hi = N3.frac (1658247812707) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-988717439249 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2088229067025 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2088229067025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219929526342104560473858061107200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2030670156583052950489 : Int) * (-2088229067025 : Int) * (219929526342104560473858061107200 : Int) = (-169620177860677572989032719501009 : Int) * 5000618474289343805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) - (1 : Rat))) = N3.frac (-169620177860677572989032719501009) (219929526342104560473858061107200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1658247812705 : Int) * (8590997122738459393510080512 : Int) = (329952002725129568785546875 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.lo) = N3.frac (329952002725129568785546875) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219929526342104560473858061107200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219929526342104560473858061107200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169620177860677572989032719501009 : Int) * 8590997122738459393510080512 + (329952002725129568785546875 : Int) * 219929526342104560473858061107200) * (219929526342104560473858061107200 : Int) = (-161173406590914256028122719501009 : Int) * 219929526342104560473858061107200 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.lo)) = N3.frac (-161173406590914256028122719501009) (219929526342104560473858061107200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-988717439231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2088229067007 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2088229067007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2030670156583052950489 : Int) * (-2088229067007 : Int) * (5498238158552614011846451527680000 : Int) = (-4240504446480387261907323034416423 : Int) * 5000618474289343805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4240504446480387261907323034416423) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1658247812707 : Int) * (8590997122738459393510080512 : Int) = (329952002725527521371640625 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.hi) = N3.frac (329952002725527521371640625) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4240504446480387261907323034416423 : Int) * 8590997122738459393510080512 + (329952002725527521371640625 : Int) * 5498238158552614011846451527680000) * (5498238158552614011846451527680000 : Int) = (-4029335164736049648229473034416423 : Int) * 5498238158552614011846451527680000 * 8590997122738459393510080512 := rfl
  have hBridge77 : ((q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.hi)) = N3.frac (-4029335164736049648229473034416423) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219929526342104560473858061107200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-805767363676 : Int) * 219929526342104560473858061107200 ≤ (-161173406590914256028122719501009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209766793032091462927189557641216 rfl
  have hInt80 : (-161173406590914256028122719501009 : Int) * 1099511627776 < ((-805767363676 : Int)+1) * 219929526342104560473858061107200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10162733310013097546668503465983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.lo))) = N3.frac (-805767363676) 1099511627776 := root129_rdn_cert (-805767363676 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498238158552614011846451527680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-805767363667 : Int)-1) * 5498238158552614011846451527680000 < (-4029335164736049648229473034416423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1727716882772075829565405372874751 rfl
  have hInt84 : (-4029335164736049648229473034416423 : Int) * 1099511627776 ≤ (-805767363667 : Int) * 5498238158552614011846451527680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3770521275780538182281046154805248 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.hi))) = N3.frac (-805767363667) 1099511627776 := root129_rup_cert (-805767363667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082E2.g.lo = N3.frac (-201441840919) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-805767363676 : Int) * 274877906944 = (-201441840919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.lo))) = q11EdgeS000G014082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082E2.g.hi = N3.frac (-805767363667) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-805767363667 : Int) * 1099511627776 = (-805767363667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082E2AtanValue.hi))) = q11EdgeS000G014082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082E2.l.lo = N3.frac (-988717439249) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-988717439249 : Int) * 1099511627776 = (-988717439249 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.lo) = q11EdgeS000G014082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082E2.l.hi = N3.frac (-988717439231) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-988717439231 : Int) * 1099511627776 = (-988717439231 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082E2LogValue.hi) = q11EdgeS000G014082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082E2.a.lo = N3.frac (1658247812705) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658247812705 : Int) * 1099511627776 = (1658247812705 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082E2AtanValue.lo = q11EdgeS000G014082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082E2.a.hi = N3.frac (1658247812707) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658247812707 : Int) * 1099511627776 = (1658247812707 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082E2AtanValue.hi = q11EdgeS000G014082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082E2_exact : edge (q11EdgeS000G014082X - 2) q11EdgeS000G014082Y = q11EdgeS000G014082E2 := by
  rw [q11EdgeS000G014082E2U_exact]
  exact q11EdgeS000G014082E2AtU_exact

end Li2Lean.P0.Q11Data
end
