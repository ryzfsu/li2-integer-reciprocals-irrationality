/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082E2U : Rat := ((1303603467354126052729 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082E2LogArgument : Rat := ((10581774932960288508713003684107422488347441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082E2AtanArgument : Rat := ((1303603467354126052729 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082E2U_exact : q11EdgeS004G001082X - 2 = q11EdgeS004G001082E2U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 1 - (2 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (1303603467354126052729 : Int) * 5338757572619232605000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082X - (2 : Rat)) = N3.frac (1303603467354126052729) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082E2U = N3.frac (1303603467354126052729) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1303603467354126052729 : Int) * 5338757572619232605000 = (1303603467354126052729 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X - (2 : Rat)) = q11EdgeS004G001082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082E2LogArgument_exact : q11EdgeS004G001082E2U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082E2LogArgument := by
  have hBridge1 : q11EdgeS004G001082E2U = N3.frac (1303603467354126052729) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1303603467354126052729 : Int) * (1303603467354126052729 : Int) * (28502332419199200701929519139095086025000000 : Int) = (1699382000097699989310503684107422488347441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082E2U * q11EdgeS004G001082E2U) = N3.frac (1699382000097699989310503684107422488347441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2U ^ 2) = (q11EdgeS004G001082E2U * q11EdgeS004G001082E2U) := pow_two q11EdgeS004G001082E2U
  have hBridge8 : (q11EdgeS004G001082E2U ^ 2) = N3.frac (1699382000097699989310503684107422488347441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1699382000097699989310503684107422488347441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (10581774932960288508713003684107422488347441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082E2U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (10581774932960288508713003684107422488347441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082E2LogArgument = N3.frac (10581774932960288508713003684107422488347441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10581774932960288508713003684107422488347441 : Int) * 28502332419199200701929519139095086025000000 = (10581774932960288508713003684107422488347441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082E2U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082E2AtanArgument_exact : q11EdgeS004G001082E2U / q11EdgeS004G001082Y = q11EdgeS004G001082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G001082E2U = N3.frac (1303603467354126052729) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1303603467354126052729 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (1303603467354126052729 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082E2U / q11EdgeS004G001082Y) = N3.frac (1303603467354126052729) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082E2AtanArgument = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303603467354126052729 : Int) * 2980334365950000000000 = (1303603467354126052729 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082E2U / q11EdgeS004G001082Y) = q11EdgeS004G001082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082E2LogK : Int := -1
def q11EdgeS004G001082E2LogDown : Rat := ((816409296627 : Rat) / 1099511627776)
def q11EdgeS004G001082E2LogUp : Rat := ((204102324157 : Rat) / 274877906944)
def q11EdgeS004G001082E2LogY : Rat := ((-283102331149 : Rat) / 1915920924403)
theorem q11EdgeS004G001082E2LogK_exact : logRed q11EdgeS004G001082E2LogArgument = q11EdgeS004G001082E2LogK := by
  have hBridge1 : q11EdgeS004G001082E2LogArgument = N3.frac (10581774932960288508713003684107422488347441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1692945720289886647777035403382173429982161 : Int) * 10581774932960288508713003684107422488347441 + (-628522968659181871115137024017715264584120 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082E2LogArgument.num = (10581774932960288508713003684107422488347441 : Int) ∧ q11EdgeS004G001082E2LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (1692945720289886647777035403382173429982161) (-628522968659181871115137024017715264584120) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 10581774932960288508713003684107422488347441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (10581774932960288508713003684107422488347441 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 10581774932960288508713003684107422488347441 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7125583104799800175482379784773771506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10581774932960288508713003684107422488347441 : Int) * 4 * (7125583104799800175482379784773771506250000 : Int) = (10581774932960288508713003684107422488347441 : Int) * 28502332419199200701929519139095086025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G001082E2LogArgument / pow2z (-2 : Int)) = N3.frac (10581774932960288508713003684107422488347441) (7125583104799800175482379784773771506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (7125583104799800175482379784773771506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7125583104799800175482379784773771506249999 rfl
  have hInt42 : (4 : Int) * 7125583104799800175482379784773771506250000 < (10581774932960288508713003684107422488347441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242992379681664824209491913227181440042322 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G001082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS004G001082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10581774932960288508713003684107422488347441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS004G001082E2LogArgument (-2) he hBridge43
theorem q11EdgeS004G001082E2LogDown_exact : rdn (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK) = q11EdgeS004G001082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G001082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G001082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G001082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G001082E2LogArgument = N3.frac (10581774932960288508713003684107422488347441) (28502332419199200701929519139095086025000000) := rfl
  have hInt11 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14251166209599600350964759569547543012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10581774932960288508713003684107422488347441 : Int) * 2 * (14251166209599600350964759569547543012500000 : Int) = (10581774932960288508713003684107422488347441 : Int) * 28502332419199200701929519139095086025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK) = N3.frac (10581774932960288508713003684107422488347441) (14251166209599600350964759569547543012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (14251166209599600350964759569547543012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (816409296627 : Int) * 14251166209599600350964759569547543012500000 ≤ (10581774932960288508713003684107422488347441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4760714750180538492760122335489577316621216 rfl
  have hInt19 : (10581774932960288508713003684107422488347441 : Int) * 1099511627776 < ((816409296627 : Int)+1) * 14251166209599600350964759569547543012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9490451459419061858204637234057965695878783 rfl
  have hBridge20 : (rdn (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK)) = N3.frac (816409296627) 1099511627776 := root129_rdn_cert (816409296627 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G001082E2LogDown = N3.frac (816409296627) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (816409296627 : Int) * 1099511627776 = (816409296627 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK)) = q11EdgeS004G001082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G001082E2LogUp_exact : rup (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK) = q11EdgeS004G001082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G001082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G001082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G001082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G001082E2LogArgument = N3.frac (10581774932960288508713003684107422488347441) (28502332419199200701929519139095086025000000) := rfl
  have hInt18 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14251166209599600350964759569547543012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10581774932960288508713003684107422488347441 : Int) * 2 * (14251166209599600350964759569547543012500000 : Int) = (10581774932960288508713003684107422488347441 : Int) * 28502332419199200701929519139095086025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK) = N3.frac (10581774932960288508713003684107422488347441) (14251166209599600350964759569547543012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (14251166209599600350964759569547543012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((816409296628 : Int)-1) * 14251166209599600350964759569547543012500000 < (10581774932960288508713003684107422488347441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4760714750180538492760122335489577316621215 rfl
  have hInt26 : (10581774932960288508713003684107422488347441 : Int) * 1099511627776 ≤ (816409296628 : Int) * 14251166209599600350964759569547543012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9490451459419061858204637234057965695878784 rfl
  have hBridge27 : (rup (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK)) = N3.frac (816409296628) 1099511627776 := root129_rup_cert (816409296628 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G001082E2LogUp = N3.frac (204102324157) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (816409296628 : Int) * 274877906944 = (204102324157 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G001082E2LogArgument / pow2z q11EdgeS004G001082E2LogK)) = q11EdgeS004G001082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G001082E2LogY_exact : logCoordinate q11EdgeS004G001082E2LogDown = q11EdgeS004G001082E2LogY := by
  have hBridge1 : q11EdgeS004G001082E2LogDown = N3.frac (816409296627) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816409296627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283102331149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082E2LogDown - (1 : Rat)) = N3.frac (-283102331149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816409296627 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1915920924403 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082E2LogDown + (1 : Rat)) = N3.frac (1915920924403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283102331149 : Int) * 1099511627776 * (1915920924403 : Int) = (-283102331149 : Int) * 1099511627776 * (1915920924403 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082E2LogDown - (1 : Rat)) / (q11EdgeS004G001082E2LogDown + (1 : Rat))) = N3.frac (-283102331149) (1915920924403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082E2LogDown = ((q11EdgeS004G001082E2LogDown - (1 : Rat)) / (q11EdgeS004G001082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082E2LogDown = N3.frac (-283102331149) (1915920924403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt23 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283102331149 : Int) * 1915920924403 = (-283102331149 : Int) * 1915920924403 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082E2LogDown = q11EdgeS004G001082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082E2LogH0 : Rat := ((211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292 : Rat) / 209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435)
def q11EdgeS004G001082E2LogH1 : Rat := ((19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457 : Rat) / 57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715)
def q11EdgeS004G001082E2LogH2 : Rat := ((3165498631004546738331397940610662986933657680542627536316305466666552613152 : Rat) / 15580307933210713337088976792992647648634734222446074493851057291192505417635)
def q11EdgeS004G001082E2LogH3 : Rat := ((123366033915097251658792582228186659288014800620925 : Rat) / 848888932692823175887287448668514889183424728342703)
def q11EdgeS004G001082E2LogH4 : Rat := ((3736327749394153540992028 : Rat) / 33036776897087214368157681)
def q11EdgeS004G001082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082E2LogP1 : Rat := ((80146929901998055660201 : Rat) / 3670752988565246040906409)
def q11EdgeS004G001082E2LogP2 : Rat := ((6423530372715790063872847760241061253975360401 : Rat) / 13474427503060685331544245216960553796562297275281)
def q11EdgeS004G001082E2LogP3 : Rat := ((514826238505407870092011475466821122214475724188903509561806967100601 : Rat) / 49461295026065756625679291406325865551221378483955792043971610448230175929)
def q11EdgeS004G001082E2LogP4 : Rat := ((41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801 : Rat) / 181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961)
def q11EdgeS004G001082E2LogP5 : Rat := ((3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001 : Rat) / 666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049)
def q11EdgeS004G001082E2LogP6 : Rat := ((265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201 : Rat) / 2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041)
theorem q11EdgeS004G001082E2LogH6_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 6 0 = q11EdgeS004G001082E2LogH6 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082E2LogH5_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 5 1 = q11EdgeS004G001082E2LogH5 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80146929901998055660201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3670752988565246040906409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH6)) = q11EdgeS004G001082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 5 0 q11EdgeS004G001082E2LogH6 q11EdgeS004G001082E2LogH5 q11EdgeS004G001082E2LogH6_exact hBridge32
theorem q11EdgeS004G001082E2LogH4_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 4 2 = q11EdgeS004G001082E2LogH4 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH4 = N3.frac (3736327749394153540992028) (33036776897087214368157681) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80146929901998055660201 : Int) * (1 : Int) * (3670752988565246040906409 : Int) = (7286084536545277787291 : Int) * 3670752988565246040906409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH5) = N3.frac (7286084536545277787291) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33036776897087214368157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3670752988565246040906409 + (7286084536545277787291 : Int) * 9) * (33036776897087214368157681 : Int) = (3736327749394153540992028 : Int) * 9 * 3670752988565246040906409 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH5)) = N3.frac (3736327749394153540992028) (33036776897087214368157681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33036776897087214368157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33036776897087214368157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3736327749394153540992028 : Int) * 33036776897087214368157681 = (3736327749394153540992028 : Int) * 33036776897087214368157681 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH5)) = q11EdgeS004G001082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 4 1 q11EdgeS004G001082E2LogH5 q11EdgeS004G001082E2LogH4 q11EdgeS004G001082E2LogH5_exact hBridge32
theorem q11EdgeS004G001082E2LogH3_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 3 3 = q11EdgeS004G001082E2LogH3 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH3 = N3.frac (123366033915097251658792582228186659288014800620925) (848888932692823175887287448668514889183424728342703) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E2LogH4 = N3.frac (3736327749394153540992028) (33036776897087214368157681) := rfl
  have hInt19 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33036776897087214368157681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121269847527546167983898206952644984169060675477529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80146929901998055660201 : Int) * (3736327749394153540992028 : Int) * (121269847527546167983898206952644984169060675477529 : Int) = (299455198221583382127767896505953588422017877628 : Int) * 3670752988565246040906409 * 33036776897087214368157681 := rfl
  have hBridge23 : ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH4) = N3.frac (299455198221583382127767896505953588422017877628) (121269847527546167983898206952644984169060675477529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121269847527546167983898206952644984169060675477529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (848888932692823175887287448668514889183424728342703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121269847527546167983898206952644984169060675477529 + (299455198221583382127767896505953588422017877628 : Int) * 7) * (848888932692823175887287448668514889183424728342703 : Int) = (123366033915097251658792582228186659288014800620925 : Int) * 7 * 121269847527546167983898206952644984169060675477529 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH4)) = N3.frac (123366033915097251658792582228186659288014800620925) (848888932692823175887287448668514889183424728342703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (848888932692823175887287448668514889183424728342703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (848888932692823175887287448668514889183424728342703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123366033915097251658792582228186659288014800620925 : Int) * 848888932692823175887287448668514889183424728342703 = (123366033915097251658792582228186659288014800620925 : Int) * 848888932692823175887287448668514889183424728342703 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH4)) = q11EdgeS004G001082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 3 2 q11EdgeS004G001082E2LogH4 q11EdgeS004G001082E2LogH3 q11EdgeS004G001082E2LogH4_exact hBridge32
theorem q11EdgeS004G001082E2LogH2_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 2 4 = q11EdgeS004G001082E2LogH2 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH2 = N3.frac (3165498631004546738331397940610662986933657680542627536316305466666552613152) (15580307933210713337088976792992647648634734222446074493851057291192505417635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E2LogH3 = N3.frac (123366033915097251658792582228186659288014800620925) (848888932692823175887287448668514889183424728342703) := rfl
  have hInt19 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (848888932692823175887287448668514889183424728342703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3116061586642142667417795358598529529726946844489214898770211458238501083527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80146929901998055660201 : Int) * (123366033915097251658792582228186659288014800620925 : Int) * (3116061586642142667417795358598529529726946844489214898770211458238501083527 : Int) = (9887408872480814182720516402426691441342167210682527509218801685610305925 : Int) * 3670752988565246040906409 * 848888932692823175887287448668514889183424728342703 := rfl
  have hBridge23 : ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH3) = N3.frac (9887408872480814182720516402426691441342167210682527509218801685610305925) (3116061586642142667417795358598529529726946844489214898770211458238501083527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3116061586642142667417795358598529529726946844489214898770211458238501083527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15580307933210713337088976792992647648634734222446074493851057291192505417635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3116061586642142667417795358598529529726946844489214898770211458238501083527 + (9887408872480814182720516402426691441342167210682527509218801685610305925 : Int) * 5) * (15580307933210713337088976792992647648634734222446074493851057291192505417635 : Int) = (3165498631004546738331397940610662986933657680542627536316305466666552613152 : Int) * 5 * 3116061586642142667417795358598529529726946844489214898770211458238501083527 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH3)) = N3.frac (3165498631004546738331397940610662986933657680542627536316305466666552613152) (15580307933210713337088976792992647648634734222446074493851057291192505417635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15580307933210713337088976792992647648634734222446074493851057291192505417635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15580307933210713337088976792992647648634734222446074493851057291192505417635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3165498631004546738331397940610662986933657680542627536316305466666552613152 : Int) * 15580307933210713337088976792992647648634734222446074493851057291192505417635 = (3165498631004546738331397940610662986933657680542627536316305466666552613152 : Int) * 15580307933210713337088976792992647648634734222446074493851057291192505417635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH3)) = q11EdgeS004G001082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 2 3 q11EdgeS004G001082E2LogH3 q11EdgeS004G001082E2LogH2 q11EdgeS004G001082E2LogH3_exact hBridge32
theorem q11EdgeS004G001082E2LogH1_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 1 5 = q11EdgeS004G001082E2LogH1 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH1 = N3.frac (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457) (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E2LogH2 = N3.frac (3165498631004546738331397940610662986933657680542627536316305466666552613152) (15580307933210713337088976792992647648634734222446074493851057291192505417635) := rfl
  have hInt19 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15580307933210713337088976792992647648634734222446074493851057291192505417635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80146929901998055660201 : Int) * (3165498631004546738331397940610662986933657680542627536316305466666552613152 : Int) * (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) = (253704996883992216475357345036216672111650568096504607148436972477908696783716786224996121115563552 : Int) * 3670752988565246040906409 * 15580307933210713337088976792992647648634734222446074493851057291192505417635 := rfl
  have hBridge23 : ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH2) = N3.frac (253704996883992216475357345036216672111650568096504607148436972477908696783716786224996121115563552) (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 + (253704996883992216475357345036216672111650568096504607148436972477908696783716786224996121115563552 : Int) * 3) * (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) = (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457 : Int) * 3 * 57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH2)) = N3.frac (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457) (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457 : Int) * 57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 = (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457 : Int) * 57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH2)) = q11EdgeS004G001082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 1 4 q11EdgeS004G001082E2LogH2 q11EdgeS004G001082E2LogH1 q11EdgeS004G001082E2LogH2_exact hBridge32
theorem q11EdgeS004G001082E2LogH0_exact : hsum (q11EdgeS004G001082E2LogY ^ 2) 0 6 = q11EdgeS004G001082E2LogH0 := by
  have hBridge1 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt2 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge6 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge8 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082E2LogH0 = N3.frac (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292) (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082E2LogH1 = N3.frac (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457) (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715) := rfl
  have hInt19 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80146929901998055660201 : Int) * (19317525633084004813502318784215795853213517556795022042287050209688413284965916018434741973946604457 : Int) * (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) = (1548240372794834346031294318811332054157655136998415073201494631114009759839063813111369085188482483419595533009853344115857 : Int) * 3670752988565246040906409 * 57191461908600037791080884317538737543305600966095552305415839711631513764546597696629237558493122715 := rfl
  have hBridge23 : ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH1) = N3.frac (1548240372794834346031294318811332054157655136998415073201494631114009759839063813111369085188482483419595533009853344115857) (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 + (1548240372794834346031294318811332054157655136998415073201494631114009759839063813111369085188482483419595533009853344115857 : Int) * 1) * (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) = (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292 : Int) * 1 * 209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH1)) = N3.frac (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292) (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292 : Int) * 209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 = (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292 : Int) * 209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082E2LogY ^ 2) * q11EdgeS004G001082E2LogH1)) = q11EdgeS004G001082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 0 5 q11EdgeS004G001082E2LogH1 q11EdgeS004G001082E2LogH0 q11EdgeS004G001082E2LogH1_exact hBridge32
theorem q11EdgeS004G001082E2LogP0_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082E2LogP0 := by
  have hBridge1 : q11EdgeS004G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082E2LogP1_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082E2LogP1 := by
  have hBridge1 : q11EdgeS004G001082E2LogP1 = N3.frac (80146929901998055660201) (3670752988565246040906409) := rfl
  have hBridge2 : q11EdgeS004G001082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt4 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge8 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge10 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80146929901998055660201 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1 * 3670752988565246040906409 := rfl
  have hBridge15 : (q11EdgeS004G001082E2LogP0 * (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80146929901998055660201 : Int) * 3670752988565246040906409 = (80146929901998055660201 : Int) * 3670752988565246040906409 := rfl
  have hBridge19 : (q11EdgeS004G001082E2LogP0 * (q11EdgeS004G001082E2LogY ^ 2)) = q11EdgeS004G001082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 0 q11EdgeS004G001082E2LogP0 q11EdgeS004G001082E2LogP1 q11EdgeS004G001082E2LogP0_exact hBridge19
theorem q11EdgeS004G001082E2LogP2_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082E2LogP2 := by
  have hBridge1 : q11EdgeS004G001082E2LogP2 = N3.frac (6423530372715790063872847760241061253975360401) (13474427503060685331544245216960553796562297275281) := rfl
  have hBridge2 : q11EdgeS004G001082E2LogP1 = N3.frac (80146929901998055660201) (3670752988565246040906409) := rfl
  have hBridge3 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt4 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge8 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge10 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge9.trans hBridge8
  have hInt11 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13474427503060685331544245216960553796562297275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80146929901998055660201 : Int) * (80146929901998055660201 : Int) * (13474427503060685331544245216960553796562297275281 : Int) = (6423530372715790063872847760241061253975360401 : Int) * 3670752988565246040906409 * 3670752988565246040906409 := rfl
  have hBridge15 : (q11EdgeS004G001082E2LogP1 * (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (6423530372715790063872847760241061253975360401) (13474427503060685331544245216960553796562297275281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13474427503060685331544245216960553796562297275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13474427503060685331544245216960553796562297275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6423530372715790063872847760241061253975360401 : Int) * 13474427503060685331544245216960553796562297275281 = (6423530372715790063872847760241061253975360401 : Int) * 13474427503060685331544245216960553796562297275281 := rfl
  have hBridge19 : (q11EdgeS004G001082E2LogP1 * (q11EdgeS004G001082E2LogY ^ 2)) = q11EdgeS004G001082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 1 q11EdgeS004G001082E2LogP1 q11EdgeS004G001082E2LogP2 q11EdgeS004G001082E2LogP1_exact hBridge19
theorem q11EdgeS004G001082E2LogP3_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082E2LogP3 := by
  have hBridge1 : q11EdgeS004G001082E2LogP3 = N3.frac (514826238505407870092011475466821122214475724188903509561806967100601) (49461295026065756625679291406325865551221378483955792043971610448230175929) := rfl
  have hBridge2 : q11EdgeS004G001082E2LogP2 = N3.frac (6423530372715790063872847760241061253975360401) (13474427503060685331544245216960553796562297275281) := rfl
  have hBridge3 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt4 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge8 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge10 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge9.trans hBridge8
  have hInt11 : (13474427503060685331544245216960553796562297275281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49461295026065756625679291406325865551221378483955792043971610448230175929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6423530372715790063872847760241061253975360401 : Int) * (80146929901998055660201 : Int) * (49461295026065756625679291406325865551221378483955792043971610448230175929 : Int) = (514826238505407870092011475466821122214475724188903509561806967100601 : Int) * 13474427503060685331544245216960553796562297275281 * 3670752988565246040906409 := rfl
  have hBridge15 : (q11EdgeS004G001082E2LogP2 * (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (514826238505407870092011475466821122214475724188903509561806967100601) (49461295026065756625679291406325865551221378483955792043971610448230175929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49461295026065756625679291406325865551221378483955792043971610448230175929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49461295026065756625679291406325865551221378483955792043971610448230175929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (514826238505407870092011475466821122214475724188903509561806967100601 : Int) * 49461295026065756625679291406325865551221378483955792043971610448230175929 = (514826238505407870092011475466821122214475724188903509561806967100601 : Int) * 49461295026065756625679291406325865551221378483955792043971610448230175929 := rfl
  have hBridge19 : (q11EdgeS004G001082E2LogP2 * (q11EdgeS004G001082E2LogY ^ 2)) = q11EdgeS004G001082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 2 q11EdgeS004G001082E2LogP2 q11EdgeS004G001082E2LogP3 q11EdgeS004G001082E2LogP2_exact hBridge19
theorem q11EdgeS004G001082E2LogP4_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082E2LogP4 := by
  have hBridge1 : q11EdgeS004G001082E2LogP4 = N3.frac (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801) (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961) := rfl
  have hBridge2 : q11EdgeS004G001082E2LogP3 = N3.frac (514826238505407870092011475466821122214475724188903509561806967100601) (49461295026065756625679291406325865551221378483955792043971610448230175929) := rfl
  have hBridge3 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt4 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge8 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge10 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge9.trans hBridge8
  have hInt11 : (49461295026065756625679291406325865551221378483955792043971610448230175929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (514826238505407870092011475466821122214475724188903509561806967100601 : Int) * (80146929901998055660201 : Int) * (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 : Int) = (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801 : Int) * 49461295026065756625679291406325865551221378483955792043971610448230175929 * 3670752988565246040906409 := rfl
  have hBridge15 : (q11EdgeS004G001082E2LogP3 * (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801) (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801 : Int) * 181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 = (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801 : Int) * 181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 := rfl
  have hBridge19 : (q11EdgeS004G001082E2LogP3 * (q11EdgeS004G001082E2LogY ^ 2)) = q11EdgeS004G001082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 3 q11EdgeS004G001082E2LogP3 q11EdgeS004G001082E2LogP4 q11EdgeS004G001082E2LogP3_exact hBridge19
theorem q11EdgeS004G001082E2LogP5_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082E2LogP5 := by
  have hBridge1 : q11EdgeS004G001082E2LogP5 = N3.frac (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001) (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049) := rfl
  have hBridge2 : q11EdgeS004G001082E2LogP4 = N3.frac (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801) (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961) := rfl
  have hBridge3 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt4 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge8 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge10 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge9.trans hBridge8
  have hInt11 : (181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41261742449202256815038470483620357489192846023836799938927469896579276730734612817838880801 : Int) * (80146929901998055660201 : Int) * (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 : Int) = (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001 : Int) * 181560196535238215209780585135043611248589209416176356525129649878195281792211421259140436693628961 * 3670752988565246040906409 := rfl
  have hBridge15 : (q11EdgeS004G001082E2LogP4 * (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001) (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001 : Int) * 666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 = (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001 : Int) * 666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 := rfl
  have hBridge19 : (q11EdgeS004G001082E2LogP4 * (q11EdgeS004G001082E2LogY ^ 2)) = q11EdgeS004G001082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 4 q11EdgeS004G001082E2LogP4 q11EdgeS004G001082E2LogP5 q11EdgeS004G001082E2LogP4_exact hBridge19
theorem q11EdgeS004G001082E2LogP6_exact : (q11EdgeS004G001082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082E2LogP6 := by
  have hBridge1 : q11EdgeS004G001082E2LogP6 = N3.frac (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201) (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041) := rfl
  have hBridge2 : q11EdgeS004G001082E2LogP5 = N3.frac (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001) (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049) := rfl
  have hBridge3 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hInt4 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge8 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge10 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge9.trans hBridge8
  have hInt11 : (666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3307001979710510845927070001600290732586642362993654580430307586070552424274952448974737272773672031828888998701001 : Int) * (80146929901998055660201 : Int) * (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 : Int) = (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201 : Int) * 666462634036219108050822047494154699927617528126221347087019853562943856908084675910893196188260856931106155517599972911049 * 3670752988565246040906409 := rfl
  have hBridge15 : (q11EdgeS004G001082E2LogP5 * (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201) (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201 : Int) * 2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 = (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201 : Int) * 2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 := rfl
  have hBridge19 : (q11EdgeS004G001082E2LogP5 * (q11EdgeS004G001082E2LogY ^ 2)) = q11EdgeS004G001082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2LogY ^ 2) 5 q11EdgeS004G001082E2LogP5 q11EdgeS004G001082E2LogP6 q11EdgeS004G001082E2LogP5_exact hBridge19
def q11EdgeS004G001082E2LogPositive : QI := ⟨((-1089454117651 : Rat) / 1099511627776), ((-136181764697 : Rat) / 137438953472)⟩
theorem q11EdgeS004G001082E2LogPositive_exact : logPos q11EdgeS004G001082E2LogArgument q11EdgeS004G001082E2LogK = q11EdgeS004G001082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082E2LogArgument q11EdgeS004G001082E2LogK q11EdgeS004G001082E2LogDown q11EdgeS004G001082E2LogUp q11EdgeS004G001082E2LogY q11EdgeS004G001082E2LogH0 q11EdgeS004G001082E2LogP6 q11EdgeS004G001082E2LogPositive
    q11EdgeS004G001082E2LogDown_exact q11EdgeS004G001082E2LogUp_exact q11EdgeS004G001082E2LogY_exact q11EdgeS004G001082E2LogH0_exact q11EdgeS004G001082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E2LogDown = N3.frac (816409296627) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082E2LogUp = N3.frac (204102324157) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G001082E2LogY = N3.frac (-283102331149) (1915920924403) := rfl
  have hBridge7 : q11EdgeS004G001082E2LogH0 = N3.frac (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292) (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435) := rfl
  have hBridge8 : q11EdgeS004G001082E2LogP6 = N3.frac (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201) (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816409296627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816409296626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1915920924403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915920924402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283102331149 : Int) * 1 < (0 : Int) * 1915920924403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283102331148 rfl
  have hBridge16 : q11EdgeS004G001082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082E2LogY) = N3.frac (283102331149) (1915920924403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283102331149) (1915920924403))
  have hInt18 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283102331149 : Int) * (211483970094203853382040239279470062531357176496758139405612748503441324685885736725042725884490652416718034521053844811096292 : Int) * (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) = (-59871604934314512025674199429739730799984016576982862506968886356077300067314852244708876544524706603672766152739799186170637807509999508 : Int) * 1915920924403 * 209935729721409019036008944960658730477199521359759724332411253872327314926046672911931356799302169933298438988043991466980435 := rfl
  have hBridge22 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0) = N3.frac (-59871604934314512025674199429739730799984016576982862506968886356077300067314852244708876544524706603672766152739799186170637807509999508) (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-59871604934314512025674199429739730799984016576982862506968886356077300067314852244708876544524706603672766152739799186170637807509999508 : Int) * (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) = (-119743209868629024051348398859479461599968033153965725013937772712154600134629704489417753089049413207345532305479598372341275615019999016 : Int) * 1 * 402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) = N3.frac (-119743209868629024051348398859479461599968033153965725013937772712154600134629704489417753089049413207345532305479598372341275615019999016) (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4687146703937233597369365700497923617639798365711382249601504479293801346552543737365323197218511102467748875453218384810497786619176568012199969299352048139523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283102331149 : Int) * (265046055853627109085563078685769172008186282169434733453586935129710207481195368509261066246092771347702856867777238100593774384454561201 : Int) * (4687146703937233597369365700497923617639798365711382249601504479293801346552543737365323197218511102467748875453218384810497786619176568012199969299352048139523 : Int) = (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * 1915920924403 * 2446419705655517156401279683747640883893545853619104412783690336137262281441228749764678707096444646119372765442542429447966709273041993342291013041 := rfl
  have hBridge32 : ((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) = N3.frac (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949) (4687146703937233597369365700497923617639798365711382249601504479293801346552543737365323197218511102467748875453218384810497786619176568012199969299352048139523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1915920924403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283102331149 : Int) * (-283102331149 : Int) * (3670752988565246040906409 : Int) = (80146929901998055660201 : Int) * 1915920924403 * 1915920924403 := rfl
  have hBridge37 : (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) = N3.frac (80146929901998055660201) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082E2LogY ^ 2) = (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogY) := pow_two q11EdgeS004G001082E2LogY
  have hBridge39 : (q11EdgeS004G001082E2LogY ^ 2) = N3.frac (80146929901998055660201) (3670752988565246040906409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3670752988565246040906409 - (80146929901998055660201 : Int) * 1) * (3670752988565246040906409 : Int) = (3590606058663247985246208 : Int) * 1 * 3670752988565246040906409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2)) = N3.frac (3590606058663247985246208) (3670752988565246040906409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4687146703937233597369365700497923617639798365711382249601504479293801346552543737365323197218511102467748875453218384810497786619176568012199969299352048139523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3670752988565246040906409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4584807914187267425199090575863183259725224363465652363875238599722100235886055413562998409245823238562847599516529845606586090899178066230466160300908531941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3590606058663247985246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * 3670752988565246040906409 * (4584807914187267425199090575863183259725224363465652363875238599722100235886055413562998409245823238562847599516529845606586090899178066230466160300908531941376 : Int) = (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * 4687146703937233597369365700497923617639798365711382249601504479293801346552543737365323197218511102467748875453218384810497786619176568012199969299352048139523 * (3590606058663247985246208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))) = N3.frac (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949) (4584807914187267425199090575863183259725224363465652363875238599722100235886055413562998409245823238562847599516529845606586090899178066230466160300908531941376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4584807914187267425199090575863183259725224363465652363875238599722100235886055413562998409245823238562847599516529845606586090899178066230466160300908531941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * (2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 : Int) = (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * 1 * 4584807914187267425199090575863183259725224363465652363875238599722100235886055413562998409245823238562847599516529845606586090899178066230466160300908531941376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2)))) = N3.frac (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949) (2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G001082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G001082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G001082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G001082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204102324157 : Int) * 1099511627776 - (816409296627 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082E2LogUp - q11EdgeS004G001082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816409296627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816409296627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816409296627 : Int) = (1 : Int) * 1099511627776 * (816409296627 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082E2LogUp - q11EdgeS004G001082E2LogDown) / q11EdgeS004G001082E2LogDown) = N3.frac (1) (816409296627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-119743209868629024051348398859479461599968033153965725013937772712154600134629704489417753089049413207345532305479598372341275615019999016 : Int) * 2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 - (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * 402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305) * (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) = (-71658449147559391509717924486681989383706127972407323606127931019916810505570733914498624707302381743569588022392970876312556286951925774386924759182381640366533 : Int) * 402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 * 2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) = N3.frac (-71658449147559391509717924486681989383706127972407323606127931019916810505570733914498624707302381743569588022392970876312556286951925774386924759182381640366533) (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-71658449147559391509717924486681989383706127972407323606127931019916810505570733914498624707302381743569588022392970876312556286951925774386924759182381640366533 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240) * (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 : Int) = (-22745194416214977878090708124341755852616169902864344490529518370984533709696404379618045754818514860606937788722577094438927818173070434832904289630473150050948817278458674357 : Int) * 240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogK : Rat) * L2.hi)) = N3.frac (-22745194416214977878090708124341755852616169902864344490529518370984533709696404379618045754818514860606937788722577094438927818173070434832904289630473150050948817278458674357) (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-119743209868629024051348398859479461599968033153965725013937772712154600134629704489417753089049413207345532305479598372341275615019999016 : Int) * 2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 + (75035156274009891709104625277226567847637094193610466036319916930951200426746868406073912849694182081452513205434820568318918489315648822868989149949 : Int) * 402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305) * (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) = (-71658449131802008692175847227770018075488548724403533825469733152289627950070981824881782342026860045133809785287943103171243967604952891630638506379893918877243 : Int) * 402220257353060329411131681772802023363688536278259994568921821573029662554098241147750104927001032763928938076850139996246999076315055305 * 2292403957093633712599545287931591629862612181732826181937619299861050117943027706781499204622911619281423799758264922803293045449589033115233080150454265970688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) = N3.frac (-71658449131802008692175847227770018075488548724403533825469733152289627950070981824881782342026860045133809785287943103171243967604952891630638506379893918877243) (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816409296627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-71658449131802008692175847227770018075488548724403533825469733152289627950070981824881782342026860045133809785287943103171243967604952891630638506379893918877243 : Int) * 816409296627 + (1 : Int) * 240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240) * (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) = (-71658449131507178125584683897152708633515016736328070115219879501950017182431615906791923308170739178208235316495742693143198231331561544640402283109083242776123 : Int) * 240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 * 816409296627 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogUp - q11EdgeS004G001082E2LogDown) / q11EdgeS004G001082E2LogDown)) = N3.frac (-71658449131507178125584683897152708633515016736328070115219879501950017182431615906791923308170739178208235316495742693143198231331561544640402283109083242776123) (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-71658449131507178125584683897152708633515016736328070115219879501950017182431615906791923308170739178208235316495742693143198231331561544640402283109083242776123 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240) * (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 : Int) = (-22745194414684119515475700437247628932868429778036762072846524882954220210985527148574028758290303221720160852917958840426447315606257724391232131785404671841690787968632996683 : Int) * 240702415494831539822952255232817121135574279081946749103450026485410262384017909212057416485405720024549498974617816894345769772206848477099473415797697926922240 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogUp - q11EdgeS004G001082E2LogDown) / q11EdgeS004G001082E2LogDown)) + ((q11EdgeS004G001082E2LogK : Rat) * L2.lo)) = N3.frac (-22745194414684119515475700437247628932868429778036762072846524882954220210985527148574028758290303221720160852917958840426447315606257724391232131785404671841690787968632996683) (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1089454117651 : Int) * 22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 ≤ (-22745194416214977878090708124341755852616169902864344490529518370984533709696404379618045754818514860606937788722577094438927818173070434832904289630473150050948817278458674357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19819111178206680192540533090441196078256449256758807651810050527357440223345374789511224108540922391690016531404171796546245481199597067157232361957273604899908697387819859968 rfl
  have hInt115 : (-22745194416214977878090708124341755852616169902864344490529518370984533709696404379618045754818514860606937788722577094438927818173070434832904289630473150050948817278458674357 : Int) * 1099511627776 < ((-1089454117651 : Int)+1) * 22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3136059977229982464525073525847668165782540676440764825859667879835768698470298009795399015143552555719565508869286388110447955633484033030019054801997819100091302612180140031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogK : Rat) * L2.hi))) = N3.frac (-1089454117651) 1099511627776 := root129_rdn_cert (-1089454117651 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1089454117576 : Int)-1) * 22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 < (-22745194414684119515475700437247628932868429778036762072846524882954220210985527148574028758290303221720160852917958840426447315606257724391232131785404671841690787968632996683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4333015849222809613302000346443905965975769609416140680868855394242281911088355399365632734518585532130218318713746928649720609401101828870278411819669588544257387529861332991 rfl
  have hInt119 : (-22745194414684119515475700437247628932868429778036762072846524882954220210985527148574028758290303221720160852917958840426447315606257724391232131785404671841690787968632996683 : Int) * 1099511627776 ≤ (-1089454117576 : Int) * 22955171155436662657065606616288864244038989933199572477669718407193208921815672799306623123684474947409582040273458184656693436833081100187251416759271424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18622155306213853043763606269844958278063220323783431796800863012950927010727317399940990389165889415279363721559711256006972827431979271316973004939601835455742612470138667008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogUp - q11EdgeS004G001082E2LogDown) / q11EdgeS004G001082E2LogDown)) + ((q11EdgeS004G001082E2LogK : Rat) * L2.lo))) = N3.frac (-1089454117576) 1099511627776 := root129_rup_cert (-1089454117576 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082E2LogPositive.lo = N3.frac (-1089454117651) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082E2LogPositive.hi = N3.frac (-136181764697) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1089454117651 : Int) * 1099511627776 = (-1089454117651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogK : Rat) * L2.hi))) = q11EdgeS004G001082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1089454117576 : Int) * 137438953472 = (-136181764697 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082E2LogY * q11EdgeS004G001082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082E2LogY) * q11EdgeS004G001082E2LogP6) / ((1 : Rat) - (q11EdgeS004G001082E2LogY ^ 2))))) + ((q11EdgeS004G001082E2LogUp - q11EdgeS004G001082E2LogDown) / q11EdgeS004G001082E2LogDown)) + ((q11EdgeS004G001082E2LogK : Rat) * L2.lo))) = q11EdgeS004G001082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082E2LogValue : QI := ⟨((-1089454117651 : Rat) / 1099511627776), ((-136181764697 : Rat) / 137438953472)⟩
theorem q11EdgeS004G001082E2LogValue_exact : logI q11EdgeS004G001082E2LogArgument = q11EdgeS004G001082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082E2LogArgument q11EdgeS004G001082E2LogK q11EdgeS004G001082E2LogPositive q11EdgeS004G001082E2LogValue q11EdgeS004G001082E2LogK_exact q11EdgeS004G001082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E2LogArgument = N3.frac (10581774932960288508713003684107422488347441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (10581774932960288508713003684107422488347441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10581774932960288508713003684107422488347440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082E2LogPositive.lo = N3.frac (-1089454117651) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082E2LogPositive.hi = N3.frac (-136181764697) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G001082E2LogValue.lo = N3.frac (-1089454117651) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082E2LogValue.hi = N3.frac (-136181764697) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1089454117651 : Int) * 1099511627776 = (-1089454117651 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082E2LogPositive.lo = q11EdgeS004G001082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-136181764697 : Int) * 137438953472 = (-136181764697 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G001082E2LogPositive.hi = q11EdgeS004G001082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082E2AtanMagnitude : Rat := ((1303603467354126052729 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082E2AtanReduced : Rat := ((1303603467354126052729 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082E2AtanRatio : Rat := ((-373127431241747894542 : Rat) / 7264272199254126052729)
def q11EdgeS004G001082E2AtanDown : Rat := ((-56476125625 : Rat) / 1099511627776)
def q11EdgeS004G001082E2AtanUp : Rat := ((-7059515703 : Rat) / 137438953472)
def q11EdgeS004G001082E2AtanIndex : Nat := 2
theorem q11EdgeS004G001082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082E2AtanArgument = q11EdgeS004G001082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082E2AtanArgument = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (1303603467354126052729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303603467354126052729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082E2AtanMagnitude = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1303603467354126052729 : Int) * 2980334365950000000000 = (1303603467354126052729 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082E2AtanArgument = q11EdgeS004G001082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082E2AtanMagnitude = q11EdgeS004G001082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G001082E2AtanMagnitude = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1303603467354126052729 : Int) * 1 ≤ (1 : Int) * 2980334365950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1676730898595873947271 rfl
  have hBridge6 : q11EdgeS004G001082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082E2AtanReduced = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1303603467354126052729 : Int) * 2980334365950000000000 = (1303603467354126052729 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082E2AtanMagnitude = q11EdgeS004G001082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082E2AtanIndex_exact : atIdx q11EdgeS004G001082E2AtanReduced = q11EdgeS004G001082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G001082E2AtanReduced = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt12 : (1 : Int) * 2980334365950000000000 ≤ (1303603467354126052729 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7448493372883008421832 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt24 : (3 : Int) * 2980334365950000000000 ≤ (1303603467354126052729 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1487824640983008421832 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1303603467354126052729 : Int) * 8 < (5 : Int) * 2980334365950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4472844090916991578167 rfl
  have hBridge37 : q11EdgeS004G001082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G001082E2AtanIndex]
theorem q11EdgeS004G001082E2AtanRatio_exact : (q11EdgeS004G001082E2AtanReduced - (q11EdgeS004G001082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082E2AtanReduced * ((q11EdgeS004G001082E2AtanIndex : Rat) / 4)) = q11EdgeS004G001082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G001082E2AtanReduced = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G001082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G001082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1303603467354126052729 : Int) * 2 - (1 : Int) * 2980334365950000000000) * (2980334365950000000000 : Int) = (-186563715620873947271 : Int) * 2980334365950000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G001082E2AtanReduced - ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-186563715620873947271) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5960668731900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1303603467354126052729 : Int) * (1 : Int) * (5960668731900000000000 : Int) = (1303603467354126052729 : Int) * 2980334365950000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G001082E2AtanReduced * ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1303603467354126052729) (5960668731900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5960668731900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5960668731900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5960668731900000000000 + (1303603467354126052729 : Int) * 1) * (5960668731900000000000 : Int) = (7264272199254126052729 : Int) * 1 * 5960668731900000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082E2AtanReduced * ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7264272199254126052729) (5960668731900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5960668731900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7264272199254126052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7264272199254126052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-186563715620873947271 : Int) * 5960668731900000000000 * (7264272199254126052729 : Int) = (-373127431241747894542 : Int) * 2980334365950000000000 * (7264272199254126052729 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082E2AtanReduced - ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082E2AtanReduced * ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-373127431241747894542) (7264272199254126052729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082E2AtanRatio = N3.frac (-373127431241747894542) (7264272199254126052729) := rfl
  have hInt35 : (7264272199254126052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7264272199254126052729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-373127431241747894542 : Int) * 7264272199254126052729 = (-373127431241747894542 : Int) * 7264272199254126052729 := rfl
  have hBridge38 : ((q11EdgeS004G001082E2AtanReduced - ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082E2AtanReduced * ((q11EdgeS004G001082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082E2AtanDown_exact : rdn q11EdgeS004G001082E2AtanRatio = q11EdgeS004G001082E2AtanDown := by
  have hBridge1 : q11EdgeS004G001082E2AtanRatio = N3.frac (-373127431241747894542) (7264272199254126052729) := rfl
  have hInt2 : 0 < (7264272199254126052729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-56476125625 : Int) * 7264272199254126052729 ≤ (-373127431241747894542 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6779309758213172082033 rfl
  have hInt4 : (-373127431241747894542 : Int) * 1099511627776 < ((-56476125625 : Int)+1) * 7264272199254126052729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484962441040953970695 rfl
  have hBridge5 : (rdn q11EdgeS004G001082E2AtanRatio) = N3.frac (-56476125625) 1099511627776 := root129_rdn_cert (-56476125625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56476125625 : Int) * 1099511627776 = (-56476125625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082E2AtanRatio) = q11EdgeS004G001082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082E2AtanUp_exact : rup q11EdgeS004G001082E2AtanRatio = q11EdgeS004G001082E2AtanUp := by
  have hBridge1 : q11EdgeS004G001082E2AtanRatio = N3.frac (-373127431241747894542) (7264272199254126052729) := rfl
  have hInt2 : 0 < (7264272199254126052729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-56476125624 : Int)-1) * 7264272199254126052729 < (-373127431241747894542 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6779309758213172082032 rfl
  have hInt4 : (-373127431241747894542 : Int) * 1099511627776 ≤ (-56476125624 : Int) * 7264272199254126052729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484962441040953970696 rfl
  have hBridge5 : (rup q11EdgeS004G001082E2AtanRatio) = N3.frac (-56476125624) 1099511627776 := root129_rup_cert (-56476125624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082E2AtanUp = N3.frac (-7059515703) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56476125624 : Int) * 137438953472 = (-7059515703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082E2AtanRatio) = q11EdgeS004G001082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082E2AtanH0 : Rat := ((1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G001082E2AtanH1 : Rat := ((492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G001082E2AtanH2 : Rat := ((1222122280058366388477589574669969376280177240783447025090354412338756207893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G001082E2AtanH3 : Rat := ((144392396193075100322579944820498742313057096363999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G001082E2AtanH4 : Rat := ((13269478040870423887002311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082E2AtanP1 : Rat := ((3189552765610781640625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082E2AtanP2 : Rat := ((10173246844615385766706464368774566650390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082E2AtanP3 : Rat := ((32448107608484161431977538136505146531383441138327121734619140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082E2AtanP4 : Rat := ((103494951361476902954356817469933527637067332560160424832571633183397352695465087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082E2AtanP5 : Rat := ((330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082E2AtanP6 : Rat := ((1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082E2AtanH6_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 6 0 = q11EdgeS004G001082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082E2AtanH5_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 5 1 = q11EdgeS004G001082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3189552765610781640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH6)) = q11EdgeS004G001082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E2AtanDown ^ 2) 5 0 q11EdgeS004G001082E2AtanH6 q11EdgeS004G001082E2AtanH5 q11EdgeS004G001082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_51b2b499ba17d773 : q11EdgeS004G001082E2AtanH4 = N3.frac (13269478040870423887002311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanH4_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 4 2 = q11EdgeS004G001082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH4 = N3.frac (13269478040870423887002311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51b2b499ba17d773
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3189552765610781640625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3189552765610781640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH5) = N3.frac (-3189552765610781640625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3189552765610781640625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269478040870423887002311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH5)) = N3.frac (13269478040870423887002311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269478040870423887002311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269478040870423887002311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH5)) = q11EdgeS004G001082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E2AtanDown ^ 2) 4 1 q11EdgeS004G001082E2AtanH5 q11EdgeS004G001082E2AtanH4 q11EdgeS004G001082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c3361a2362490ba4 : q11EdgeS004G001082E2AtanH3 = N3.frac (144392396193075100322579944820498742313057096363999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanH3_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 3 3 = q11EdgeS004G001082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH3 = N3.frac (144392396193075100322579944820498742313057096363999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3361a2362490ba4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E2AtanH4 = N3.frac (13269478040870423887002311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51b2b499ba17d773
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3189552765610781640625 : Int) * (13269478040870423887002311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-42323700383469797083550516916182376125746484375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH4) = N3.frac (-42323700383469797083550516916182376125746484375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-42323700383469797083550516916182376125746484375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144392396193075100322579944820498742313057096363999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH4)) = N3.frac (144392396193075100322579944820498742313057096363999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144392396193075100322579944820498742313057096363999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144392396193075100322579944820498742313057096363999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH4)) = q11EdgeS004G001082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E2AtanDown ^ 2) 3 2 q11EdgeS004G001082E2AtanH4 q11EdgeS004G001082E2AtanH3 q11EdgeS004G001082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_59a1fbab8f9d52ff : q11EdgeS004G001082E2AtanH2 = N3.frac (1222122280058366388477589574669969376280177240783447025090354412338756207893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanH2_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 2 4 = q11EdgeS004G001082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH2 = N3.frac (1222122280058366388477589574669969376280177240783447025090354412338756207893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59a1fbab8f9d52ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E2AtanH3 = N3.frac (144392396193075100322579944820498742313057096363999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3361a2362490ba4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3189552765610781640625 : Int) * (144392396193075100322579944820498742313057096363999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-460547166610790384727118668974631037653819950271382577583737031405859375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH3) = N3.frac (-460547166610790384727118668974631037653819950271382577583737031405859375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-460547166610790384727118668974631037653819950271382577583737031405859375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222122280058366388477589574669969376280177240783447025090354412338756207893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH3)) = N3.frac (1222122280058366388477589574669969376280177240783447025090354412338756207893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222122280058366388477589574669969376280177240783447025090354412338756207893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222122280058366388477589574669969376280177240783447025090354412338756207893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH3)) = q11EdgeS004G001082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E2AtanDown ^ 2) 2 3 q11EdgeS004G001082E2AtanH3 q11EdgeS004G001082E2AtanH2 q11EdgeS004G001082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f22417c2399a9e9 : q11EdgeS004G001082E2AtanH1 = N3.frac (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanH1_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 1 5 = q11EdgeS004G001082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH1 = N3.frac (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f22417c2399a9e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E2AtanH2 = N3.frac (1222122280058366388477589574669969376280177240783447025090354412338756207893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59a1fbab8f9d52ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3189552765610781640625 : Int) * (1222122280058366388477589574669969376280177240783447025090354412338756207893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-779604699654943345402034942387094608608416914318765767979892745006498437275401246814758022890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH2) = N3.frac (-779604699654943345402034942387094608608416914318765767979892745006498437275401246814758022890625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-779604699654943345402034942387094608608416914318765767979892745006498437275401246814758022890625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH2)) = N3.frac (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH2)) = q11EdgeS004G001082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E2AtanDown ^ 2) 1 4 q11EdgeS004G001082E2AtanH2 q11EdgeS004G001082E2AtanH1 q11EdgeS004G001082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d964ec8d9b3a40fd : q11EdgeS004G001082E2AtanH0 = N3.frac (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanH0_exact : hsum (-q11EdgeS004G001082E2AtanDown ^ 2) 0 6 = q11EdgeS004G001082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge8 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (-3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082E2AtanH0 = N3.frac (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d964ec8d9b3a40fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082E2AtanH1 = N3.frac (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f22417c2399a9e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3189552765610781640625 : Int) * (492633400598075285687847979182779443864616327750068024089786718661926258218052565808489484059458431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1571280225309835117787805728111785985914398169310531146223015099477335951456160158907001629492269049625507520535168359375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH1) = N3.frac (-1571280225309835117787805728111785985914398169310531146223015099477335951456160158907001629492269049625507520535168359375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1571280225309835117787805728111785985914398169310531146223015099477335951456160158907001629492269049625507520535168359375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH1)) = N3.frac (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082E2AtanDown ^ 2)) * q11EdgeS004G001082E2AtanH1)) = q11EdgeS004G001082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082E2AtanDown ^ 2) 0 5 q11EdgeS004G001082E2AtanH1 q11EdgeS004G001082E2AtanH0 q11EdgeS004G001082E2AtanH1_exact hBridge33
theorem q11EdgeS004G001082E2AtanP0_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2a02604087550d9f : q11EdgeS004G001082E2AtanP1 = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanP1_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP1 = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a02604087550d9f
  have hBridge2 : q11EdgeS004G001082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge10 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3189552765610781640625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E2AtanP0 * (q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3189552765610781640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3189552765610781640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E2AtanP0 * (q11EdgeS004G001082E2AtanDown ^ 2)) = q11EdgeS004G001082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2AtanDown ^ 2) 0 q11EdgeS004G001082E2AtanP0 q11EdgeS004G001082E2AtanP1 q11EdgeS004G001082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6bafa9bdce689c9d : q11EdgeS004G001082E2AtanP2 = N3.frac (10173246844615385766706464368774566650390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanP2_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP2 = N3.frac (10173246844615385766706464368774566650390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bafa9bdce689c9d
  have hBridge2 : q11EdgeS004G001082E2AtanP1 = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a02604087550d9f
  have hBridge3 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge10 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3189552765610781640625 : Int) * (3189552765610781640625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10173246844615385766706464368774566650390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E2AtanP1 * (q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (10173246844615385766706464368774566650390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10173246844615385766706464368774566650390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10173246844615385766706464368774566650390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E2AtanP1 * (q11EdgeS004G001082E2AtanDown ^ 2)) = q11EdgeS004G001082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2AtanDown ^ 2) 1 q11EdgeS004G001082E2AtanP1 q11EdgeS004G001082E2AtanP2 q11EdgeS004G001082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_198b10a5506a871d : q11EdgeS004G001082E2AtanP3 = N3.frac (32448107608484161431977538136505146531383441138327121734619140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanP3_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP3 = N3.frac (32448107608484161431977538136505146531383441138327121734619140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_198b10a5506a871d
  have hBridge2 : q11EdgeS004G001082E2AtanP2 = N3.frac (10173246844615385766706464368774566650390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bafa9bdce689c9d
  have hBridge3 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge10 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10173246844615385766706464368774566650390625 : Int) * (3189552765610781640625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (32448107608484161431977538136505146531383441138327121734619140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E2AtanP2 * (q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (32448107608484161431977538136505146531383441138327121734619140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32448107608484161431977538136505146531383441138327121734619140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (32448107608484161431977538136505146531383441138327121734619140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E2AtanP2 * (q11EdgeS004G001082E2AtanDown ^ 2)) = q11EdgeS004G001082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2AtanDown ^ 2) 2 q11EdgeS004G001082E2AtanP2 q11EdgeS004G001082E2AtanP3 q11EdgeS004G001082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_846936702d8fbbcd : q11EdgeS004G001082E2AtanP4 = N3.frac (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanP4_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP4 = N3.frac (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_846936702d8fbbcd
  have hBridge2 : q11EdgeS004G001082E2AtanP3 = N3.frac (32448107608484161431977538136505146531383441138327121734619140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_198b10a5506a871d
  have hBridge3 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge10 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32448107608484161431977538136505146531383441138327121734619140625 : Int) * (3189552765610781640625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E2AtanP3 * (q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E2AtanP3 * (q11EdgeS004G001082E2AtanDown ^ 2)) = q11EdgeS004G001082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2AtanDown ^ 2) 3 q11EdgeS004G001082E2AtanP3 q11EdgeS004G001082E2AtanP4 q11EdgeS004G001082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7da1a53750fc7e36 : q11EdgeS004G001082E2AtanP5 = N3.frac (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanP5_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP5 = N3.frac (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7da1a53750fc7e36
  have hBridge2 : q11EdgeS004G001082E2AtanP4 = N3.frac (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_846936702d8fbbcd
  have hBridge3 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge10 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103494951361476902954356817469933527637067332560160424832571633183397352695465087890625 : Int) * (3189552765610781640625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E2AtanP4 * (q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E2AtanP4 * (q11EdgeS004G001082E2AtanDown ^ 2)) = q11EdgeS004G001082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2AtanDown ^ 2) 4 q11EdgeS004G001082E2AtanP4 q11EdgeS004G001082E2AtanP5 q11EdgeS004G001082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9851fb43765a901f : q11EdgeS004G001082E2AtanP6 = N3.frac (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanP6_exact : (q11EdgeS004G001082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G001082E2AtanP6 = N3.frac (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9851fb43765a901f
  have hBridge2 : q11EdgeS004G001082E2AtanP5 = N3.frac (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7da1a53750fc7e36
  have hBridge3 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56476125625 : Int) * (-56476125625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3189552765610781640625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082E2AtanDown ^ 2) = (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanDown) := pow_two q11EdgeS004G001082E2AtanDown
  have hBridge10 : (q11EdgeS004G001082E2AtanDown ^ 2) = N3.frac (3189552765610781640625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330102608341751986490672896167332753906951688678295976812990780473105871437092000633128918707370758056640625 : Int) * (3189552765610781640625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082E2AtanP5 * (q11EdgeS004G001082E2AtanDown ^ 2)) = N3.frac (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082E2AtanP5 * (q11EdgeS004G001082E2AtanDown ^ 2)) = q11EdgeS004G001082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082E2AtanDown ^ 2) 5 q11EdgeS004G001082E2AtanP5 q11EdgeS004G001082E2AtanP6 q11EdgeS004G001082E2AtanP5_exact hBridge19
def q11EdgeS004G001082E2AtanSeries : QI := ⟨((-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125 : Rat) / (9009 * 2 ^ 520)), ((-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G001082E2AtanShifted : QI := ⟨((6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G001082E2AtanPositive : QI := ⟨((6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G001082E2AtanValue : QI := ⟨((226679700427 : Rat) / 549755813888), ((56669925107 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_13beba2845b8b08c : q11EdgeS004G001082E2AtanSeries.lo = N3.frac (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05f74ca2dcb29560 : q11EdgeS004G001082E2AtanSeries.hi = N3.frac (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanSeries_exact : atser q11EdgeS004G001082E2AtanRatio = q11EdgeS004G001082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082E2AtanRatio q11EdgeS004G001082E2AtanDown q11EdgeS004G001082E2AtanUp q11EdgeS004G001082E2AtanH0 q11EdgeS004G001082E2AtanP6 q11EdgeS004G001082E2AtanSeries
    q11EdgeS004G001082E2AtanDown_exact q11EdgeS004G001082E2AtanUp_exact q11EdgeS004G001082E2AtanH0_exact q11EdgeS004G001082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E2AtanDown = N3.frac (-56476125625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082E2AtanUp = N3.frac (-7059515703) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G001082E2AtanH0 = N3.frac (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d964ec8d9b3a40fd
  have hBridge7 : q11EdgeS004G001082E2AtanP6 = N3.frac (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9851fb43765a901f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56476125625 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56476125624 rfl
  have hBridge11 : q11EdgeS004G001082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-56476125625 : Int) * (1787927885288917817513764180469975442924571716261341363245423918983191466106214787719437228193643248135455390656578844550193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-100975239858017512082208171022847504655273129646897370161657318954874543503242515944475644153765987908131025659304398057534046485995625 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanH0) = N3.frac (-100975239858017512082208171022847504655273129646897370161657318954874543503242515944475644153765987908131025659304398057534046485995625) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082E2AtanDown) = N3.frac (56476125625) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56476125625) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56476125625 : Int) * (1052879687371767726153135471676700115680286085306865459335794486324678308090274132024445471890320646934924297966063022613525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) = N3.frac (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) / (13 : Rat)) = N3.frac (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-100975239858017512082208171022847504655273129646897370161657318954874543503242515944475644153765987908131025659304398057534046485995625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanH0) - (((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) / (13 : Rat))) = N3.frac (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-100975239858017512082208171022847504655273129646897370161657318954874543503242515944475644153765987908131025659304398057534046485995625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (59462565492018680180545076886056945118611869289730000356421658468854876665418775720900418041440155077828055851796307251788675785064697265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1586930469879788665842668056538572506721388815842435117480359958038234925099981158377848060993210706272759415791851464164164162187727278222641388794721349161875 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanH0) + (((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) / (13 : Rat))) = N3.frac (-1586930469879788665842668056538572506721388815842435117480359958038234925099981158377848060993210706272759415791851464164164162187727278222641388794721349161875) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7059515703 : Int) * 1099511627776 - (-56476125625 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G001082E2AtanUp - q11EdgeS004G001082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1586930469879788665842668056538572506721388815842435117480359958038234925099981158377848060993210706272759415791851464164164162187727278222641388794721349161875 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanH0) + (((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G001082E2AtanUp - q11EdgeS004G001082E2AtanDown)) = N3.frac (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082E2AtanSeries.lo = N3.frac (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13beba2845b8b08c
  have hBridge53 : q11EdgeS004G001082E2AtanSeries.hi = N3.frac (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05f74ca2dcb29560
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanH0) - (((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) / (13 : Rat))) = q11EdgeS004G001082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082E2AtanDown * q11EdgeS004G001082E2AtanH0) + (((-q11EdgeS004G001082E2AtanDown) * q11EdgeS004G001082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G001082E2AtanUp - q11EdgeS004G001082E2AtanDown)) = q11EdgeS004G001082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e5a49fbe11a08016 : q11EdgeS004G001082E2AtanShifted.lo = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe224339d334cecd : q11EdgeS004G001082E2AtanShifted.hi = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanShifted_exact : atanS q11EdgeS004G001082E2AtanReduced = q11EdgeS004G001082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082E2AtanReduced q11EdgeS004G001082E2AtanRatio q11EdgeS004G001082E2AtanIndex q11EdgeS004G001082E2AtanSeries q11EdgeS004G001082E2AtanShifted
    q11EdgeS004G001082E2AtanIndex_exact q11EdgeS004G001082E2AtanRatio_exact q11EdgeS004G001082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082E2AtanSeries.lo = N3.frac (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13beba2845b8b08c
  have hBridge9 : q11EdgeS004G001082E2AtanSeries.hi = N3.frac (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05f74ca2dcb29560
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1586930469879788748257783828476463236956865379917361051876410793604015419100399796210707119263633855440738821227906402033849572777409129201746026894391759318125 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G001082E2AtanSeries.lo) = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1586930469851664833152871282526055697278182180593945996813091232940144780050716184382820792521546868590260416623672583341691409922062187409746680632396980966291 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G001082E2AtanSeries.hi) = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082E2AtanShifted.lo = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a49fbe11a08016
  have hBridge21 : q11EdgeS004G001082E2AtanShifted.hi = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe224339d334cecd
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G001082E2AtanSeries.lo) = q11EdgeS004G001082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G001082E2AtanSeries.hi) = q11EdgeS004G001082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1c8dfaf1d7748b13 : q11EdgeS004G001082E2AtanPositive.lo = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cf8ba224a635a3a : q11EdgeS004G001082E2AtanPositive.hi = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082E2AtanPositive_exact : atanP q11EdgeS004G001082E2AtanMagnitude = q11EdgeS004G001082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082E2AtanMagnitude q11EdgeS004G001082E2AtanReduced q11EdgeS004G001082E2AtanShifted q11EdgeS004G001082E2AtanPositive
    q11EdgeS004G001082E2AtanReduced_exact q11EdgeS004G001082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E2AtanMagnitude = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hInt5 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1303603467354126052729 : Int) * 1 ≤ (1 : Int) * 2980334365950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1676730898595873947271 rfl
  have hBridge8 : q11EdgeS004G001082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082E2AtanShifted.lo = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5a49fbe11a08016
  have hBridge10 : q11EdgeS004G001082E2AtanShifted.hi = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe224339d334cecd
  have hBridge11 : q11EdgeS004G001082E2AtanPositive.lo = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c8dfaf1d7748b13
  have hBridge12 : q11EdgeS004G001082E2AtanPositive.hi = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cf8ba224a635a3a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G001082E2AtanShifted.lo = q11EdgeS004G001082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G001082E2AtanShifted.hi = q11EdgeS004G001082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G001082E2AtanValue_exact : atanI q11EdgeS004G001082E2AtanArgument = q11EdgeS004G001082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082E2AtanArgument q11EdgeS004G001082E2AtanMagnitude q11EdgeS004G001082E2AtanPositive q11EdgeS004G001082E2AtanValue
    q11EdgeS004G001082E2AtanMagnitude_exact q11EdgeS004G001082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E2AtanArgument = N3.frac (1303603467354126052729) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (1303603467354126052729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303603467354126052729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082E2AtanPositive.lo = N3.frac (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c8dfaf1d7748b13
  have hBridge10 : q11EdgeS004G001082E2AtanPositive.hi = N3.frac (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cf8ba224a635a3a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (453359400854 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12878842298550864059042449062507168706202976687605914809052654458462042566761055560484889709527473908732386129895409397123285354676329879782611649208397164324392176848667148288 rfl
  have hInt13 : (6079771012300953458589080339092662170538721025007016387536908860560206342197954544623784830959183859647395071786758989330336310341199766659884044219834296914369712915071788463 : Int) * 1099511627776 < ((453359400854 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1866145694717306994431963926852751674956887408795070535174831509126992119143800971986800421354561367153782938757184942737733777434610873226106703317947027675607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS004G001082E2AtanPositive.lo) = N3.frac (453359400854) 1099511627776 := root129_rdn_cert (453359400854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((453359400856 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2575777104803873529366233344260152419642989841373091164335472975199082428067816681735255085998151088486947697708497787585071907695027137468038181513541649926031576263406125055 rfl
  have hInt17 : (1215954202462872797271999553518230488530105499888266718098288843413822556421225141682305070097676856819583734902700283882822689818828357731565161262574523679394913853617282781 : Int) * 1099511627776 ≤ (453359400856 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 373220493849760681328649253611831656588982977907105904510024218318724509113154624759082940178255966690286116022021080387131918727161013133705488991727188473968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS004G001082E2AtanPositive.hi) = N3.frac (453359400856) 1099511627776 := root129_rup_cert (453359400856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082E2AtanValue.lo = N3.frac (226679700427) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G001082E2AtanValue.hi = N3.frac (56669925107) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (453359400854 : Int) * 549755813888 = (226679700427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082E2AtanPositive.lo) = q11EdgeS004G001082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (453359400856 : Int) * 137438953472 = (56669925107 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082E2AtanPositive.hi) = q11EdgeS004G001082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082E2 : EV := ⟨⟨((-148400192319 : Rat) / 1099511627776), ((-37100048077 : Rat) / 274877906944)⟩, ⟨((-1089454117651 : Rat) / 2199023255552), ((-136181764697 : Rat) / 274877906944)⟩, ⟨((226679700427 : Rat) / 549755813888), ((56669925107 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G001082E2AtU_exact : edge q11EdgeS004G001082E2U q11EdgeS004G001082Y = q11EdgeS004G001082E2 := by
  refine q11Edge082_exact q11EdgeS004G001082E2U q11EdgeS004G001082Y q11EdgeS004G001082E2LogArgument q11EdgeS004G001082E2AtanArgument q11EdgeS004G001082E2LogValue q11EdgeS004G001082E2AtanValue q11EdgeS004G001082E2
    q11EdgeS004G001082E2LogArgument_exact q11EdgeS004G001082E2AtanArgument_exact q11EdgeS004G001082E2LogValue_exact q11EdgeS004G001082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082E2U = N3.frac (1303603467354126052729) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (1303603467354126052729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303603467354126052729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082E2LogValue.lo = N3.frac (-1089454117651) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082E2LogValue.hi = N3.frac (-136181764697) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1089454117651 : Int) * (2199023255552 : Int) = (-1089454117651 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) = N3.frac (-1089454117651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-136181764697 : Int) * (274877906944 : Int) = (-136181764697 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) = N3.frac (-136181764697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082E2AtanValue.lo = N3.frac (226679700427) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G001082E2AtanValue.hi = N3.frac (56669925107) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1089454117651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3288477373203 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3288477373203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1303603467354126052729 : Int) * (-3288477373203 : Int) * (11740052057944037938735045672960000 : Int) = (-4286870506023019206462008989620987 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4286870506023019206462008989620987) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (226679700427 : Int) * (4585957835134389819818377216 : Int) = (1055595783196623420719765625 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.lo) = N3.frac (1055595783196623420719765625) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4286870506023019206462008989620987 : Int) * 4585957835134389819818377216 + (1055595783196623420719765625 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (-1584545301039663249419408989620987 : Int) * 11740052057944037938735045672960000 * 4585957835134389819818377216 := rfl
  have hBridge57 : ((q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.lo)) = N3.frac (-1584545301039663249419408989620987) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-136181764697 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-411059671641 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) - (1 : Rat)) = N3.frac (-411059671641) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1303603467354126052729 : Int) * (-411059671641 : Int) * (1467506507243004742341880709120000 : Int) = (-535858813240656118301306191958289 : Int) * 5338757572619232605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) - (1 : Rat))) = N3.frac (-535858813240656118301306191958289) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1146489458783597454954594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (56669925107 : Int) * (1146489458783597454954594304 : Int) = (263898945800320048291640625 : Int) * 1067751514523846521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.hi) = N3.frac (263898945800320048291640625) (1146489458783597454954594304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1146489458783597454954594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-535858813240656118301306191958289 : Int) * 1146489458783597454954594304 + (263898945800320048291640625 : Int) * 1467506507243004742341880709120000) * (1467506507243004742341880709120000 : Int) = (-198068162616246456488006191958289 : Int) * 1467506507243004742341880709120000 * 1146489458783597454954594304 := rfl
  have hBridge77 : ((q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.hi)) = N3.frac (-198068162616246456488006191958289) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-148400192319 : Int) * 11740052057944037938735045672960000 ≤ (-1584545301039663249419408989620987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3034877339693252346453872332505088 rfl
  have hInt80 : (-1584545301039663249419408989620987 : Int) * 1099511627776 < ((-148400192319 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8705174718250785592281173340454911 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.lo))) = N3.frac (-148400192319) 1099511627776 := root129_rdn_cert (-148400192319 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1467506507243004742341880709120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-148400192308 : Int)-1) * 1467506507243004742341880709120000 < (-198068162616246456488006191958289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780192962214447917319830672244735 rfl
  have hInt84 : (-198068162616246456488006191958289 : Int) * 1099511627776 ≤ (-148400192308 : Int) * 1467506507243004742341880709120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687313545028556825022050036875264 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.hi))) = N3.frac (-148400192308) 1099511627776 := root129_rup_cert (-148400192308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082E2.g.lo = N3.frac (-148400192319) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-148400192319 : Int) * 1099511627776 = (-148400192319 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.lo))) = q11EdgeS004G001082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082E2.g.hi = N3.frac (-37100048077) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-148400192308 : Int) * 274877906944 = (-37100048077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082E2AtanValue.hi))) = q11EdgeS004G001082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082E2.l.lo = N3.frac (-1089454117651) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1089454117651 : Int) * 2199023255552 = (-1089454117651 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.lo) = q11EdgeS004G001082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082E2.l.hi = N3.frac (-136181764697) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-136181764697 : Int) * 274877906944 = (-136181764697 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082E2LogValue.hi) = q11EdgeS004G001082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082E2.a.lo = N3.frac (226679700427) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (226679700427 : Int) * 549755813888 = (226679700427 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G001082E2AtanValue.lo = q11EdgeS004G001082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082E2.a.hi = N3.frac (56669925107) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (56669925107 : Int) * 137438953472 = (56669925107 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G001082E2AtanValue.hi = q11EdgeS004G001082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082E2_exact : edge (q11EdgeS004G001082X - 2) q11EdgeS004G001082Y = q11EdgeS004G001082E2 := by
  rw [q11EdgeS004G001082E2U_exact]
  exact q11EdgeS004G001082E2AtU_exact

end Li2Lean.P0.Q11Data
end
