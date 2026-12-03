/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082E2U : Rat := ((507990117890765729129 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082E2LogArgument : Rat := ((258084086589070073313750620376718999098641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082E2AtanArgument : Rat := ((507990117890765729129 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082E2U_exact : q11EdgeS000G002082X - 2 = q11EdgeS000G002082E2U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 1 - (2 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (507990117890765729129 : Int) * 1250004595902350605000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082X - (2 : Rat)) = N3.frac (507990117890765729129) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082E2U = N3.frac (507990117890765729129) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507990117890765729129 : Int) * 1250004595902350605000 = (507990117890765729129 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X - (2 : Rat)) = q11EdgeS000G002082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082E2LogArgument_exact : q11EdgeS000G002082E2U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082E2LogArgument := by
  have hBridge1 : q11EdgeS000G002082E2U = N3.frac (507990117890765729129) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507990117890765729129 : Int) * (507990117890765729129 : Int) * (1562511489776998830916296564343866025000000 : Int) = (258053959874674063713125620376718999098641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082E2U * q11EdgeS000G002082E2U) = N3.frac (258053959874674063713125620376718999098641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2U ^ 2) = (q11EdgeS000G002082E2U * q11EdgeS000G002082E2U) := pow_two q11EdgeS000G002082E2U
  have hBridge8 : (q11EdgeS000G002082E2U ^ 2) = N3.frac (258053959874674063713125620376718999098641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((258053959874674063713125620376718999098641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (258084086589070073313750620376718999098641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082E2U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (258084086589070073313750620376718999098641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082E2LogArgument = N3.frac (258084086589070073313750620376718999098641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258084086589070073313750620376718999098641 : Int) * 1562511489776998830916296564343866025000000 = (258084086589070073313750620376718999098641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082E2U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082E2AtanArgument_exact : q11EdgeS000G002082E2U / q11EdgeS000G002082Y = q11EdgeS000G002082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G002082E2U = N3.frac (507990117890765729129) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507990117890765729129 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (507990117890765729129 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082E2U / q11EdgeS000G002082Y) = N3.frac (507990117890765729129) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082E2AtanArgument = N3.frac (507990117890765729129) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (507990117890765729129 : Int) * 5488780775000000000 = (507990117890765729129 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082E2U / q11EdgeS000G002082Y) = q11EdgeS000G002082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082E2LogK : Int := -3
def q11EdgeS000G002082E2LogDown : Rat := ((1452873561597 : Rat) / 1099511627776)
def q11EdgeS000G002082E2LogUp : Rat := ((726436780799 : Rat) / 549755813888)
def q11EdgeS000G002082E2LogY : Rat := ((353361933821 : Rat) / 2552385189373)
theorem q11EdgeS000G002082E2LogK_exact : logRed q11EdgeS000G002082E2LogArgument = q11EdgeS000G002082E2LogK := by
  have hBridge1 : q11EdgeS000G002082E2LogArgument = N3.frac (258084086589070073313750620376718999098641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-593396246750480168469211602044031105033039 : Int) * 258084086589070073313750620376718999098641 + (98012801396959381216840258178581395437341 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082E2LogArgument.num = (258084086589070073313750620376718999098641 : Int) ∧ q11EdgeS000G002082E2LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-593396246750480168469211602044031105033039) (98012801396959381216840258178581395437341) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 258084086589070073313750620376718999098641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258084086589070073313750620376718999098641 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258084086589070073313750620376718999098641 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195313936222124853864537070542983253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258084086589070073313750620376718999098641 : Int) * 8 * (195313936222124853864537070542983253125000 : Int) = (258084086589070073313750620376718999098641 : Int) * 1562511489776998830916296564343866025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G002082E2LogArgument / pow2z (-3 : Int)) = N3.frac (258084086589070073313750620376718999098641) (195313936222124853864537070542983253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (195313936222124853864537070542983253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195313936222124853864537070542983253124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (258084086589070073313750620376718999098641 : Int) * 3 ≤ (4 : Int) * 195313936222124853864537070542983253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7003485121289195516896421041776015204077 rfl
  have hBridge43 : (q11EdgeS000G002082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195313936222124853864537070542983253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195313936222124853864537070542983253124999 rfl
  have hInt46 : (2 : Int) * 195313936222124853864537070542983253125000 ≤ (258084086589070073313750620376718999098641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383624387322960512212177720044190491045923 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G002082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258084086589070073313750620376718999098641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G002082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G002082E2LogDown_exact : rdn (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK) = q11EdgeS000G002082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G002082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G002082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G002082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G002082E2LogArgument = N3.frac (258084086589070073313750620376718999098641) (1562511489776998830916296564343866025000000) := rfl
  have hInt11 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195313936222124853864537070542983253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258084086589070073313750620376718999098641 : Int) * 8 * (195313936222124853864537070542983253125000 : Int) = (258084086589070073313750620376718999098641 : Int) * 1562511489776998830916296564343866025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK) = N3.frac (258084086589070073313750620376718999098641) (195313936222124853864537070542983253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195313936222124853864537070542983253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1452873561597 : Int) * 195313936222124853864537070542983253125000 ≤ (258084086589070073313750620376718999098641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62724573946479920715227387848112458827416 rfl
  have hInt19 : (258084086589070073313750620376718999098641 : Int) * 1099511627776 < ((1452873561597 : Int)+1) * 195313936222124853864537070542983253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132589362275644933149309682694870794297583 rfl
  have hBridge20 : (rdn (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK)) = N3.frac (1452873561597) 1099511627776 := root129_rdn_cert (1452873561597 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G002082E2LogDown = N3.frac (1452873561597) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1452873561597 : Int) * 1099511627776 = (1452873561597 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK)) = q11EdgeS000G002082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G002082E2LogUp_exact : rup (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK) = q11EdgeS000G002082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G002082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G002082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G002082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G002082E2LogArgument = N3.frac (258084086589070073313750620376718999098641) (1562511489776998830916296564343866025000000) := rfl
  have hInt18 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195313936222124853864537070542983253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258084086589070073313750620376718999098641 : Int) * 8 * (195313936222124853864537070542983253125000 : Int) = (258084086589070073313750620376718999098641 : Int) * 1562511489776998830916296564343866025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK) = N3.frac (258084086589070073313750620376718999098641) (195313936222124853864537070542983253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195313936222124853864537070542983253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1452873561598 : Int)-1) * 195313936222124853864537070542983253125000 < (258084086589070073313750620376718999098641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62724573946479920715227387848112458827415 rfl
  have hInt26 : (258084086589070073313750620376718999098641 : Int) * 1099511627776 ≤ (1452873561598 : Int) * 195313936222124853864537070542983253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132589362275644933149309682694870794297584 rfl
  have hBridge27 : (rup (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK)) = N3.frac (1452873561598) 1099511627776 := root129_rup_cert (1452873561598 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G002082E2LogUp = N3.frac (726436780799) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1452873561598 : Int) * 549755813888 = (726436780799 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G002082E2LogArgument / pow2z q11EdgeS000G002082E2LogK)) = q11EdgeS000G002082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G002082E2LogY_exact : logCoordinate q11EdgeS000G002082E2LogDown = q11EdgeS000G002082E2LogY := by
  have hBridge1 : q11EdgeS000G002082E2LogDown = N3.frac (1452873561597) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1452873561597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353361933821 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082E2LogDown - (1 : Rat)) = N3.frac (353361933821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1452873561597 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552385189373 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082E2LogDown + (1 : Rat)) = N3.frac (2552385189373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353361933821 : Int) * 1099511627776 * (2552385189373 : Int) = (353361933821 : Int) * 1099511627776 * (2552385189373 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082E2LogDown - (1 : Rat)) / (q11EdgeS000G002082E2LogDown + (1 : Rat))) = N3.frac (353361933821) (2552385189373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082E2LogDown = ((q11EdgeS000G002082E2LogDown - (1 : Rat)) / (q11EdgeS000G002082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082E2LogDown = N3.frac (353361933821) (2552385189373) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt23 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353361933821 : Int) * 2552385189373 = (353361933821 : Int) * 2552385189373 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082E2LogDown = q11EdgeS000G002082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082E2LogH0 : Rat := ((40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452 : Rat) / 40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785)
def q11EdgeS000G002082E2LogH1 : Rat := ((2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187 : Rat) / 6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665)
def q11EdgeS000G002082E2LogH2 : Rat := ((194269536143432546312899812041239781859037394897374823732739175259643898003552 : Rat) / 958033144380536505471411292599351622352530757489448239074879875796097238212385)
def q11EdgeS000G002082E2LogH3 : Rat := ((4265269847838872030616111048009895768377665700467615 : Rat) / 29411562568688044021882728912199540353561621436134213)
def q11EdgeS000G002082E2LogH4 : Rat := ((72785153610700546846404788 : Rat) / 644952345338133862141179771)
def q11EdgeS000G002082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082E2LogP1 : Rat := ((124864656273716783660041 : Rat) / 6514670154930645072133129)
def q11EdgeS000G002082E2LogP2 : Rat := ((15591182386353440141195758478989687771860121681 : Rat) / 42440927227544075067651845472149408879598299330641)
def q11EdgeS000G002082E2LogP3 : Rat := ((1946787629572849693896746161040410359529740623135029675138198797448921 : Rat) / 276488641956864792343841642885815764026704403315858077655087987242740905689)
def q11EdgeS000G002082E2LogP4 : Rat := ((243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761 : Rat) / 1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881)
def q11EdgeS000G002082E2LogP5 : Rat := ((30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201 : Rat) / 11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649)
def q11EdgeS000G002082E2LogP6 : Rat := ((3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241 : Rat) / 76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721)
theorem q11EdgeS000G002082E2LogH6_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 6 0 = q11EdgeS000G002082E2LogH6 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082E2LogH5_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 5 1 = q11EdgeS000G002082E2LogH5 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124864656273716783660041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6514670154930645072133129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH6)) = q11EdgeS000G002082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 5 0 q11EdgeS000G002082E2LogH6 q11EdgeS000G002082E2LogH5 q11EdgeS000G002082E2LogH6_exact hBridge32
theorem q11EdgeS000G002082E2LogH4_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 4 2 = q11EdgeS000G002082E2LogH4 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH4 = N3.frac (72785153610700546846404788) (644952345338133862141179771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71661371704237095793464419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124864656273716783660041 : Int) * (1 : Int) * (71661371704237095793464419 : Int) = (124864656273716783660041 : Int) * 6514670154930645072133129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH5) = N3.frac (124864656273716783660041) (71661371704237095793464419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71661371704237095793464419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644952345338133862141179771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71661371704237095793464419 + (124864656273716783660041 : Int) * 9) * (644952345338133862141179771 : Int) = (72785153610700546846404788 : Int) * 9 * 71661371704237095793464419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH5)) = N3.frac (72785153610700546846404788) (644952345338133862141179771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644952345338133862141179771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644952345338133862141179771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72785153610700546846404788 : Int) * 644952345338133862141179771 = (72785153610700546846404788 : Int) * 644952345338133862141179771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH5)) = q11EdgeS000G002082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 4 1 q11EdgeS000G002082E2LogH5 q11EdgeS000G002082E2LogH4 q11EdgeS000G002082E2LogH5_exact hBridge32
theorem q11EdgeS000G002082E2LogH3_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 3 3 = q11EdgeS000G002082E2LogH3 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH3 = N3.frac (4265269847838872030616111048009895768377665700467615) (29411562568688044021882728912199540353561621436134213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E2LogH4 = N3.frac (72785153610700546846404788) (644952345338133862141179771) := rfl
  have hInt19 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644952345338133862141179771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4201651795526863431697532701742791479080231633733459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124864656273716783660041 : Int) * (72785153610700546846404788 : Int) * (4201651795526863431697532701742791479080231633733459 : Int) = (9088293187429799845511192323872041328204866676308 : Int) * 6514670154930645072133129 * 644952345338133862141179771 := rfl
  have hBridge23 : ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH4) = N3.frac (9088293187429799845511192323872041328204866676308) (4201651795526863431697532701742791479080231633733459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4201651795526863431697532701742791479080231633733459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29411562568688044021882728912199540353561621436134213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4201651795526863431697532701742791479080231633733459 + (9088293187429799845511192323872041328204866676308 : Int) * 7) * (29411562568688044021882728912199540353561621436134213 : Int) = (4265269847838872030616111048009895768377665700467615 : Int) * 7 * 4201651795526863431697532701742791479080231633733459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH4)) = N3.frac (4265269847838872030616111048009895768377665700467615) (29411562568688044021882728912199540353561621436134213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29411562568688044021882728912199540353561621436134213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29411562568688044021882728912199540353561621436134213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4265269847838872030616111048009895768377665700467615 : Int) * 29411562568688044021882728912199540353561621436134213 = (4265269847838872030616111048009895768377665700467615 : Int) * 29411562568688044021882728912199540353561621436134213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH4)) = q11EdgeS000G002082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 3 2 q11EdgeS000G002082E2LogH4 q11EdgeS000G002082E2LogH3 q11EdgeS000G002082E2LogH4_exact hBridge32
theorem q11EdgeS000G002082E2LogH2_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 2 4 = q11EdgeS000G002082E2LogH2 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH2 = N3.frac (194269536143432546312899812041239781859037394897374823732739175259643898003552) (958033144380536505471411292599351622352530757489448239074879875796097238212385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E2LogH3 = N3.frac (4265269847838872030616111048009895768377665700467615) (29411562568688044021882728912199540353561621436134213) := rfl
  have hInt19 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29411562568688044021882728912199540353561621436134213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191606628876107301094282258519870324470506151497889647814975975159219447642477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124864656273716783660041 : Int) * (4265269847838872030616111048009895768377665700467615 : Int) * (191606628876107301094282258519870324470506151497889647814975975159219447642477 : Int) = (532581453465049043723510704273891477706248679897035183552640020084890072215 : Int) * 6514670154930645072133129 * 29411562568688044021882728912199540353561621436134213 := rfl
  have hBridge23 : ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH3) = N3.frac (532581453465049043723510704273891477706248679897035183552640020084890072215) (191606628876107301094282258519870324470506151497889647814975975159219447642477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191606628876107301094282258519870324470506151497889647814975975159219447642477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (958033144380536505471411292599351622352530757489448239074879875796097238212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191606628876107301094282258519870324470506151497889647814975975159219447642477 + (532581453465049043723510704273891477706248679897035183552640020084890072215 : Int) * 5) * (958033144380536505471411292599351622352530757489448239074879875796097238212385 : Int) = (194269536143432546312899812041239781859037394897374823732739175259643898003552 : Int) * 5 * 191606628876107301094282258519870324470506151497889647814975975159219447642477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH3)) = N3.frac (194269536143432546312899812041239781859037394897374823732739175259643898003552) (958033144380536505471411292599351622352530757489448239074879875796097238212385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (958033144380536505471411292599351622352530757489448239074879875796097238212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (958033144380536505471411292599351622352530757489448239074879875796097238212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194269536143432546312899812041239781859037394897374823732739175259643898003552 : Int) * 958033144380536505471411292599351622352530757489448239074879875796097238212385 = (194269536143432546312899812041239781859037394897374823732739175259643898003552 : Int) * 958033144380536505471411292599351622352530757489448239074879875796097238212385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH3)) = q11EdgeS000G002082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 2 3 q11EdgeS000G002082E2LogH3 q11EdgeS000G002082E2LogH2 q11EdgeS000G002082E2LogH3_exact hBridge32
theorem q11EdgeS000G002082E2LogH1_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 1 5 = q11EdgeS000G002082E2LogH1 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH1 = N3.frac (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187) (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E2LogH2 = N3.frac (194269536143432546312899812041239781859037394897374823732739175259643898003552) (958033144380536505471411292599351622352530757489448239074879875796097238212385) := rfl
  have hInt19 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (958033144380536505471411292599351622352530757489448239074879875796097238212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124864656273716783660041 : Int) * (194269536143432546312899812041239781859037394897374823732739175259643898003552 : Int) * (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) = (24257398855004104150872745452906872429489266066586284734480066119294740868236422722774994095378465632 : Int) * 6514670154930645072133129 * 958033144380536505471411292599351622352530757489448239074879875796097238212385 := rfl
  have hBridge23 : ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH2) = N3.frac (24257398855004104150872745452906872429489266066586284734480066119294740868236422722774994095378465632) (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 + (24257398855004104150872745452906872429489266066586284734480066119294740868236422722774994095378465632 : Int) * 3) * (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) = (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187 : Int) * 3 * 6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH2)) = N3.frac (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187) (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187 : Int) * 6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 = (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187 : Int) * 6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH2)) = q11EdgeS000G002082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 1 4 q11EdgeS000G002082E2LogH2 q11EdgeS000G002082E2LogH1 q11EdgeS000G002082E2LogH2_exact hBridge32
theorem q11EdgeS000G002082E2LogH0_exact : hsum (q11EdgeS000G002082E2LogY ^ 2) 0 6 = q11EdgeS000G002082E2LogH0 := by
  have hBridge1 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt2 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge6 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge8 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082E2LogH0 = N3.frac (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452) (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082E2LogH1 = N3.frac (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187) (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665) := rfl
  have hInt19 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124864656273716783660041 : Int) * (2104680709898418375970877290175194703986539787364442048516856286416624480030057265128546600376277333187 : Int) * (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) = (262800233407388240004409153956832863295006737437932836532871404306626806516531360606167023376236224022284386486723244695080667 : Int) * 6514670154930645072133129 * 6241269933130242815460013634166863494671151563893567291347128660891989217485462527217314818842696602665 := rfl
  have hBridge23 : ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH1) = N3.frac (262800233407388240004409153956832863295006737437932836532871404306626806516531360606167023376236224022284386486723244695080667) (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 + (262800233407388240004409153956832863295006737437932836532871404306626806516531360606167023376236224022284386486723244695080667 : Int) * 1) * (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) = (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452 : Int) * 1 * 40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH1)) = N3.frac (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452) (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452 : Int) * 40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 = (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452 : Int) * 40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082E2LogY ^ 2) * q11EdgeS000G002082E2LogH1)) = q11EdgeS000G002082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 0 5 q11EdgeS000G002082E2LogH1 q11EdgeS000G002082E2LogH0 q11EdgeS000G002082E2LogH1_exact hBridge32
theorem q11EdgeS000G002082E2LogP0_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082E2LogP0 := by
  have hBridge1 : q11EdgeS000G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082E2LogP1_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082E2LogP1 := by
  have hBridge1 : q11EdgeS000G002082E2LogP1 = N3.frac (124864656273716783660041) (6514670154930645072133129) := rfl
  have hBridge2 : q11EdgeS000G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt4 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge8 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge10 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124864656273716783660041 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 1 * 6514670154930645072133129 := rfl
  have hBridge15 : (q11EdgeS000G002082E2LogP0 * (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124864656273716783660041 : Int) * 6514670154930645072133129 = (124864656273716783660041 : Int) * 6514670154930645072133129 := rfl
  have hBridge19 : (q11EdgeS000G002082E2LogP0 * (q11EdgeS000G002082E2LogY ^ 2)) = q11EdgeS000G002082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 0 q11EdgeS000G002082E2LogP0 q11EdgeS000G002082E2LogP1 q11EdgeS000G002082E2LogP0_exact hBridge19
theorem q11EdgeS000G002082E2LogP2_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082E2LogP2 := by
  have hBridge1 : q11EdgeS000G002082E2LogP2 = N3.frac (15591182386353440141195758478989687771860121681) (42440927227544075067651845472149408879598299330641) := rfl
  have hBridge2 : q11EdgeS000G002082E2LogP1 = N3.frac (124864656273716783660041) (6514670154930645072133129) := rfl
  have hBridge3 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt4 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge8 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge10 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge9.trans hBridge8
  have hInt11 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42440927227544075067651845472149408879598299330641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124864656273716783660041 : Int) * (124864656273716783660041 : Int) * (42440927227544075067651845472149408879598299330641 : Int) = (15591182386353440141195758478989687771860121681 : Int) * 6514670154930645072133129 * 6514670154930645072133129 := rfl
  have hBridge15 : (q11EdgeS000G002082E2LogP1 * (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (15591182386353440141195758478989687771860121681) (42440927227544075067651845472149408879598299330641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42440927227544075067651845472149408879598299330641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42440927227544075067651845472149408879598299330641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15591182386353440141195758478989687771860121681 : Int) * 42440927227544075067651845472149408879598299330641 = (15591182386353440141195758478989687771860121681 : Int) * 42440927227544075067651845472149408879598299330641 := rfl
  have hBridge19 : (q11EdgeS000G002082E2LogP1 * (q11EdgeS000G002082E2LogY ^ 2)) = q11EdgeS000G002082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 1 q11EdgeS000G002082E2LogP1 q11EdgeS000G002082E2LogP2 q11EdgeS000G002082E2LogP1_exact hBridge19
theorem q11EdgeS000G002082E2LogP3_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082E2LogP3 := by
  have hBridge1 : q11EdgeS000G002082E2LogP3 = N3.frac (1946787629572849693896746161040410359529740623135029675138198797448921) (276488641956864792343841642885815764026704403315858077655087987242740905689) := rfl
  have hBridge2 : q11EdgeS000G002082E2LogP2 = N3.frac (15591182386353440141195758478989687771860121681) (42440927227544075067651845472149408879598299330641) := rfl
  have hBridge3 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt4 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge8 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge10 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge9.trans hBridge8
  have hInt11 : (42440927227544075067651845472149408879598299330641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276488641956864792343841642885815764026704403315858077655087987242740905689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15591182386353440141195758478989687771860121681 : Int) * (124864656273716783660041 : Int) * (276488641956864792343841642885815764026704403315858077655087987242740905689 : Int) = (1946787629572849693896746161040410359529740623135029675138198797448921 : Int) * 42440927227544075067651845472149408879598299330641 * 6514670154930645072133129 := rfl
  have hBridge15 : (q11EdgeS000G002082E2LogP2 * (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (1946787629572849693896746161040410359529740623135029675138198797448921) (276488641956864792343841642885815764026704403315858077655087987242740905689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276488641956864792343841642885815764026704403315858077655087987242740905689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276488641956864792343841642885815764026704403315858077655087987242740905689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1946787629572849693896746161040410359529740623135029675138198797448921 : Int) * 276488641956864792343841642885815764026704403315858077655087987242740905689 = (1946787629572849693896746161040410359529740623135029675138198797448921 : Int) * 276488641956864792343841642885815764026704403315858077655087987242740905689 := rfl
  have hBridge19 : (q11EdgeS000G002082E2LogP2 * (q11EdgeS000G002082E2LogY ^ 2)) = q11EdgeS000G002082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 2 q11EdgeS000G002082E2LogP2 q11EdgeS000G002082E2LogP3 q11EdgeS000G002082E2LogP2_exact hBridge19
theorem q11EdgeS000G002082E2LogP4_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082E2LogP4 := by
  have hBridge1 : q11EdgeS000G002082E2LogP4 = N3.frac (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761) (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881) := rfl
  have hBridge2 : q11EdgeS000G002082E2LogP3 = N3.frac (1946787629572849693896746161040410359529740623135029675138198797448921) (276488641956864792343841642885815764026704403315858077655087987242740905689) := rfl
  have hBridge3 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt4 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge8 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge10 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge9.trans hBridge8
  have hInt11 : (276488641956864792343841642885815764026704403315858077655087987242740905689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1946787629572849693896746161040410359529740623135029675138198797448921 : Int) * (124864656273716783660041 : Int) * (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 : Int) = (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761 : Int) * 276488641956864792343841642885815764026704403315858077655087987242740905689 * 6514670154930645072133129 := rfl
  have hBridge15 : (q11EdgeS000G002082E2LogP3 * (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761) (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761 : Int) * 1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 = (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761 : Int) * 1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 := rfl
  have hBridge19 : (q11EdgeS000G002082E2LogP3 * (q11EdgeS000G002082E2LogY ^ 2)) = q11EdgeS000G002082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 3 q11EdgeS000G002082E2LogP3 q11EdgeS000G002082E2LogP4 q11EdgeS000G002082E2LogP3_exact hBridge19
theorem q11EdgeS000G002082E2LogP5_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082E2LogP5 := by
  have hBridge1 : q11EdgeS000G002082E2LogP5 = N3.frac (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201) (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649) := rfl
  have hBridge2 : q11EdgeS000G002082E2LogP4 = N3.frac (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761) (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881) := rfl
  have hBridge3 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt4 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge8 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge10 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge9.trans hBridge8
  have hInt11 : (1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243084968204537752403958245084476819818400674166608612239228173226104175296255135408126265761 : Int) * (124864656273716783660041 : Int) * (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 : Int) = (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201 : Int) * 1801232303933692010233770168590725395287489628829312349595130926664354752521057006411923468641470881 * 6514670154930645072133129 := rfl
  have hBridge15 : (q11EdgeS000G002082E2LogP4 * (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201) (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201 : Int) * 11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 = (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201 : Int) * 11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 := rfl
  have hBridge19 : (q11EdgeS000G002082E2LogP4 * (q11EdgeS000G002082E2LogY ^ 2)) = q11EdgeS000G002082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 4 q11EdgeS000G002082E2LogP4 q11EdgeS000G002082E2LogP5 q11EdgeS000G002082E2LogP4_exact hBridge19
theorem q11EdgeS000G002082E2LogP6_exact : (q11EdgeS000G002082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082E2LogP6 := by
  have hBridge1 : q11EdgeS000G002082E2LogP6 = N3.frac (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241) (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721) := rfl
  have hBridge2 : q11EdgeS000G002082E2LogP5 = N3.frac (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201) (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649) := rfl
  have hBridge3 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hInt4 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge8 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge10 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge9.trans hBridge8
  have hInt11 : (11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30352721000166979745982824399590158991908145052548112421560930295204385077938964740259159356669092567819035442156201 : Int) * (124864656273716783660041 : Int) * (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 : Int) = (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241 : Int) * 11734434332533788101521098019693767232899240297322728051721350305758501997801211669833744613987450051449730043690918808916649 * 6514670154930645072133129 := rfl
  have hBridge15 : (q11EdgeS000G002082E2LogP5 * (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241) (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241 : Int) * 76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 = (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241 : Int) * 76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 := rfl
  have hBridge19 : (q11EdgeS000G002082E2LogP5 * (q11EdgeS000G002082E2LogY ^ 2)) = q11EdgeS000G002082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2LogY ^ 2) 5 q11EdgeS000G002082E2LogP5 q11EdgeS000G002082E2LogP6 q11EdgeS000G002082E2LogP5_exact hBridge19
def q11EdgeS000G002082E2LogPositive : QI := ⟨((-1979961271585 : Rat) / 1099511627776), ((-1979961271553 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082E2LogPositive_exact : logPos q11EdgeS000G002082E2LogArgument q11EdgeS000G002082E2LogK = q11EdgeS000G002082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082E2LogArgument q11EdgeS000G002082E2LogK q11EdgeS000G002082E2LogDown q11EdgeS000G002082E2LogUp q11EdgeS000G002082E2LogY q11EdgeS000G002082E2LogH0 q11EdgeS000G002082E2LogP6 q11EdgeS000G002082E2LogPositive
    q11EdgeS000G002082E2LogDown_exact q11EdgeS000G002082E2LogUp_exact q11EdgeS000G002082E2LogY_exact q11EdgeS000G002082E2LogH0_exact q11EdgeS000G002082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2LogDown = N3.frac (1452873561597) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082E2LogUp = N3.frac (726436780799) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082E2LogY = N3.frac (353361933821) (2552385189373) := rfl
  have hBridge7 : q11EdgeS000G002082E2LogH0 = N3.frac (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452) (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785) := rfl
  have hBridge8 : q11EdgeS000G002082E2LogP6 = N3.frac (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241) (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1452873561597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452873561596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552385189373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552385189372 rfl
  have hInt15 : (0 : Int) * 2552385189373 ≤ (353361933821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353361933821 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G002082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353361933821 : Int) * (40922615195636964011775013792195736325290874367661185535747350213759836228897729796580092110842750652295598987875756917591269452 : Int) * (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) = (14460494442542917845070201088379232025655799676880717065833157596010713453103557804156274300597700252534082031283307797284169106825002936092 : Int) * 2552385189373 * 40659814962229575771770604638238903461995867630223252699214478809453209422381198435973925087466514428273314601389033672896188785 := rfl
  have hBridge21 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0) = N3.frac (14460494442542917845070201088379232025655799676880717065833157596010713453103557804156274300597700252534082031283307797284169106825002936092) (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14460494442542917845070201088379232025655799676880717065833157596010713453103557804156274300597700252534082031283307797284169106825002936092 : Int) * (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) = (28920988885085835690140402176758464051311599353761434131666315192021426906207115608312548601195400505068164062566615594568338213650005872184 : Int) * 1 * 103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) = N3.frac (28920988885085835690140402176758464051311599353761434131666315192021426906207115608312548601195400505068164062566615594568338213650005872184) (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195119559397616312070409049684267709241525500262169042395841272367339126513147034833524975641991962372736494140851943304378893704112853644209739678635069543909933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353361933821 : Int) * (3789982074657875036037401231131021089937891552838030607426411797731580342178464625292244514201747460830089944864502171077677893497604064241 : Int) * (195119559397616312070409049684267709241525500262169042395841272367339126513147034833524975641991962372736494140851943304378893704112853644209739678635069543909933 : Int) = (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * 2552385189373 * 76445969131151374027382191948636225864216213336919028337603503777976600538862382041713574267427234773452579993933717724077271705650863380715992564721 := rfl
  have hBridge31 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) = N3.frac (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861) (195119559397616312070409049684267709241525500262169042395841272367339126513147034833524975641991962372736494140851943304378893704112853644209739678635069543909933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552385189373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (353361933821 : Int) * (353361933821 : Int) * (6514670154930645072133129 : Int) = (124864656273716783660041 : Int) * 2552385189373 * 2552385189373 := rfl
  have hBridge36 : (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) = N3.frac (124864656273716783660041) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G002082E2LogY ^ 2) = (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogY) := pow_two q11EdgeS000G002082E2LogY
  have hBridge38 : (q11EdgeS000G002082E2LogY ^ 2) = N3.frac (124864656273716783660041) (6514670154930645072133129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6514670154930645072133129 - (124864656273716783660041 : Int) * 1) * (6514670154930645072133129 : Int) = (6389805498656928288473088 : Int) * 1 * 6514670154930645072133129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2)) = N3.frac (6389805498656928288473088) (6514670154930645072133129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195119559397616312070409049684267709241525500262169042395841272367339126513147034833524975641991962372736494140851943304378893704112853644209739678635069543909933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6514670154930645072133129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191379763500502039900658451137374734652273893770837605180457559169706374951903860256191080106472426218048346477659070052620974649490318009457136750432875001675776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6389805498656928288473088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * 6514670154930645072133129 * (191379763500502039900658451137374734652273893770837605180457559169706374951903860256191080106472426218048346477659070052620974649490318009457136750432875001675776 : Int) = (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * 195119559397616312070409049684267709241525500262169042395841272367339126513147034833524975641991962372736494140851943304378893704112853644209739678635069543909933 * (6389805498656928288473088 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))) = N3.frac (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861) (191379763500502039900658451137374734652273893770837605180457559169706374951903860256191080106472426218048346477659070052620974649490318009457136750432875001675776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191379763500502039900658451137374734652273893770837605180457559169706374951903860256191080106472426218048346477659070052620974649490318009457136750432875001675776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * (95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 : Int) = (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * 1 * 191379763500502039900658451137374734652273893770837605180457559169706374951903860256191080106472426218048346477659070052620974649490318009457136750432875001675776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2)))) = N3.frac (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861) (95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G002082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G002082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G002082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G002082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726436780799 : Int) * 1099511627776 - (1452873561597 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G002082E2LogUp - q11EdgeS000G002082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452873561597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1452873561597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1452873561597 : Int) = (1 : Int) * 1099511627776 * (1452873561597 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G002082E2LogUp - q11EdgeS000G002082E2LogDown) / q11EdgeS000G002082E2LogDown) = N3.frac (1) (1452873561597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28920988885085835690140402176758464051311599353761434131666315192021426906207115608312548601195400505068164062566615594568338213650005872184 : Int) * 95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 - (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * 103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805) * (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) = (10266638544179804307573863433783167806319814494221661982411921674338594197184740150371405117437575133618636894336291047501709976708870298003962084667346723228299859 : Int) * 103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 * 95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) = N3.frac (10266638544179804307573863433783167806319814494221661982411921674338594197184740150371405117437575133618636894336291047501709976708870298003962084667346723228299859) (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G002082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10266638544179804307573863433783167806319814494221661982411921674338594197184740150371405117437575133618636894336291047501709976708870298003962084667346723228299859 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880) * (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 : Int) = (-6326794130261699589380346130815406814111363371180491212061137007070263322857795814955918510291476021837680974437684594936886607190538795135279487886654890119797363245192161000477 : Int) * 36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogK : Rat) * L2.hi)) = N3.frac (-6326794130261699589380346130815406814111363371180491212061137007070263322857795814955918510291476021837680974437684594936886607190538795135279487886654890119797363245192161000477) (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28920988885085835690140402176758464051311599353761434131666315192021426906207115608312548601195400505068164062566615594568338213650005872184 : Int) * 95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 + (1339235395048032319700736163915743799362788523894227096233384156797520330794611151893907668811908180896397032822687754988461236052455053570388874594861 : Int) * 103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805) * (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) = (10266638545211015561760848319952734652534937219731009145810476538438299997918830805083255704395884038603806193626516762775179548049985449764352475916546156666342829 : Int) * 103779509512241474598532167347086115770062187909910817578952580904409725514127063114597998200063335017804620914268754720040612549372183781805 * 95689881750251019950329225568687367326136946885418802590228779584853187475951930128095540053236213109024173238829535026310487324745159004728568375216437500837888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) = N3.frac (10266638545211015561760848319952734652534937219731009145810476538438299997918830805083255704395884038603806193626516762775179548049985449764352475916546156666342829) (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452873561597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10266638545211015561760848319952734652534937219731009145810476538438299997918830805083255704395884038603806193626516762775179548049985449764352475916546156666342829 : Int) * 1452873561597 + (1 : Int) * 36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880) * (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) = (10266638545236372623412759319849225910183846528780073648023270767389238919613791665429140861206734246032433472646899336260375604015978413558349885462499099591101869 : Int) * 36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 * 1452873561597 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogUp - q11EdgeS000G002082E2LogDown) / q11EdgeS000G002082E2LogDown)) = N3.frac (10266638545236372623412759319849225910183846528780073648023270767389238919613791665429140861206734246032433472646899336260375604015978413558349885462499099591101869) (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G002082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10266638545236372623412759319849225910183846528780073648023270767389238919613791665429140861206734246032433472646899336260375604015978413558349885462499099591101869 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880) * (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 : Int) = (-6326794130160937382735389761464248859713526467599802203837313720374467935644969490924256410901075746444028351540336561518270450860625061795037444042886480866365708651402584916963 : Int) * 36840604473846642680876751843944636420562724550886238997238080140168477178241493099316782920495942046974306696949370985129537620026886216820498824458328437822586880 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogUp - q11EdgeS000G002082E2LogDown) / q11EdgeS000G002082E2LogDown)) + ((q11EdgeS000G002082E2LogK : Rat) * L2.lo)) = N3.frac (-6326794130160937382735389761464248859713526467599802203837313720374467935644969490924256410901075746444028351540336561518270450860625061795037444042886480866365708651402584916963) (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979961271585 : Int) * 3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 ≤ (-6326794130261699589380346130815406814111363371180491212061137007070263322857795814955918510291476021837680974437684594936886607190538795135279487886654890119797363245192161000477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626909220460053199698683876071904713901908548943314891652076023941508302095117265236666360977662660578004785337499704690045250139095824900781321297555659486013252450469017550848 rfl
  have hInt114 : (-6326794130261699589380346130815406814111363371180491212061137007070263322857795814955918510291476021837680974437684594936886607190538795135279487886654890119797363245192161000477 : Int) * 1099511627776 < ((-1979961271585 : Int)+1) * 3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2886484608298820041809490242346277317783226772758329910178032632004124363371333721560359598084526636809529041199572570960888742249332502356422622380187149601986747549530982449151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogK : Rat) * L2.hi))) = N3.frac (-1979961271585) 1099511627776 := root129_rdn_cert (-1979961271585 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979961271553 : Int)-1) * 3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 < (-6326794130160937382735389761464248859713526467599802203837313720374467935644969490924256410901075746444028351540336561518270450860625061795037444042886480866365708651402584916963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500918375432644078736045595564293481029647967999318531987018419033782954270358538073365736323469021719481740383355227147026512684548952422422559494308034140578112455946075635711 rfl
  have hInt118 : (-6326794130160937382735389761464248859713526467599802203837313720374467935644969490924256410901075746444028351540336561518270450860625061795037444042886480866365708651402584916963 : Int) * 1099511627776 ≤ (-1979961271553 : Int) * 3513393828758873241508174118418182031685135321701644801830108655945632665466450986797025959062189297387533826537072275650933992388428327257203943677742809088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1012475453326229162772128522853888550655487353702326269843090236911849711196092448723660222738720275668052086153717048503907479703879374834781384183434774947421887544053924364288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogUp - q11EdgeS000G002082E2LogDown) / q11EdgeS000G002082E2LogDown)) + ((q11EdgeS000G002082E2LogK : Rat) * L2.lo))) = N3.frac (-1979961271553) 1099511627776 := root129_rup_cert (-1979961271553 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G002082E2LogPositive.lo = N3.frac (-1979961271585) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G002082E2LogPositive.hi = N3.frac (-1979961271553) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979961271585 : Int) * 1099511627776 = (-1979961271585 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogK : Rat) * L2.hi))) = q11EdgeS000G002082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979961271553 : Int) * 1099511627776 = (-1979961271553 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082E2LogY * q11EdgeS000G002082E2LogP6) / ((1 : Rat) - (q11EdgeS000G002082E2LogY ^ 2))))) + ((q11EdgeS000G002082E2LogUp - q11EdgeS000G002082E2LogDown) / q11EdgeS000G002082E2LogDown)) + ((q11EdgeS000G002082E2LogK : Rat) * L2.lo))) = q11EdgeS000G002082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G002082E2LogValue : QI := ⟨((-1979961271585 : Rat) / 1099511627776), ((-1979961271553 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082E2LogValue_exact : logI q11EdgeS000G002082E2LogArgument = q11EdgeS000G002082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082E2LogArgument q11EdgeS000G002082E2LogK q11EdgeS000G002082E2LogPositive q11EdgeS000G002082E2LogValue q11EdgeS000G002082E2LogK_exact q11EdgeS000G002082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2LogArgument = N3.frac (258084086589070073313750620376718999098641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (258084086589070073313750620376718999098641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258084086589070073313750620376718999098640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082E2LogPositive.lo = N3.frac (-1979961271585) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082E2LogPositive.hi = N3.frac (-1979961271553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082E2LogValue.lo = N3.frac (-1979961271585) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082E2LogValue.hi = N3.frac (-1979961271553) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1979961271585 : Int) * 1099511627776 = (-1979961271585 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082E2LogPositive.lo = q11EdgeS000G002082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1979961271553 : Int) * 1099511627776 = (-1979961271553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082E2LogPositive.hi = q11EdgeS000G002082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082E2AtanMagnitude : Rat := ((507990117890765729129 : Rat) / 5488780775000000000)
def q11EdgeS000G002082E2AtanReduced : Rat := ((5488780775000000000 : Rat) / 507990117890765729129)
def q11EdgeS000G002082E2AtanRatio : Rat := ((5488780775000000000 : Rat) / 507990117890765729129)
def q11EdgeS000G002082E2AtanDown : Rat := ((742506851 : Rat) / 68719476736)
def q11EdgeS000G002082E2AtanUp : Rat := ((11880109617 : Rat) / 1099511627776)
def q11EdgeS000G002082E2AtanIndex : Nat := 0
theorem q11EdgeS000G002082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082E2AtanArgument = q11EdgeS000G002082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082E2AtanArgument = N3.frac (507990117890765729129) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (507990117890765729129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507990117890765729129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082E2AtanMagnitude = N3.frac (507990117890765729129) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507990117890765729129 : Int) * 5488780775000000000 = (507990117890765729129 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082E2AtanArgument = q11EdgeS000G002082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082E2AtanMagnitude = q11EdgeS000G002082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G002082E2AtanMagnitude = N3.frac (507990117890765729129) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (507990117890765729129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502501337115765729128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (507990117890765729129 : Int) = (5488780775000000000 : Int) * 1 * (507990117890765729129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082E2AtanMagnitude) = N3.frac (5488780775000000000) (507990117890765729129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082E2AtanReduced = N3.frac (5488780775000000000) (507990117890765729129) := rfl
  have hInt14 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 507990117890765729129 = (5488780775000000000 : Int) * 507990117890765729129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082E2AtanMagnitude) = q11EdgeS000G002082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082E2AtanIndex_exact : atIdx q11EdgeS000G002082E2AtanReduced = q11EdgeS000G002082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G002082E2AtanReduced = N3.frac (5488780775000000000) (507990117890765729129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (507990117890765729129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507990117890765729128 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 507990117890765729129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464079871690765729128 rfl
  have hBridge13 : q11EdgeS000G002082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082E2AtanIndex]
theorem q11EdgeS000G002082E2AtanRatio_exact : (q11EdgeS000G002082E2AtanReduced - (q11EdgeS000G002082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082E2AtanReduced * ((q11EdgeS000G002082E2AtanIndex : Rat) / 4)) = q11EdgeS000G002082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G002082E2AtanReduced = N3.frac (5488780775000000000) (507990117890765729129) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 507990117890765729129) * (507990117890765729129 : Int) = (5488780775000000000 : Int) * 507990117890765729129 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082E2AtanReduced - ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (507990117890765729129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 507990117890765729129 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082E2AtanReduced * ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082E2AtanReduced * ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (507990117890765729129 : Int) = (5488780775000000000 : Int) * 507990117890765729129 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082E2AtanReduced - ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082E2AtanReduced * ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (507990117890765729129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082E2AtanRatio = N3.frac (5488780775000000000) (507990117890765729129) := rfl
  have hInt35 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (507990117890765729129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 507990117890765729129 = (5488780775000000000 : Int) * 507990117890765729129 := rfl
  have hBridge38 : ((q11EdgeS000G002082E2AtanReduced - ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082E2AtanReduced * ((q11EdgeS000G002082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082E2AtanDown_exact : rdn q11EdgeS000G002082E2AtanRatio = q11EdgeS000G002082E2AtanDown := by
  have hBridge1 : q11EdgeS000G002082E2AtanRatio = N3.frac (5488780775000000000) (507990117890765729129) := rfl
  have hInt2 : 0 < (507990117890765729129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11880109616 : Int) * 507990117890765729129 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38805230171315795536 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((11880109616 : Int)+1) * 507990117890765729129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469184887719449933592 rfl
  have hBridge5 : (rdn q11EdgeS000G002082E2AtanRatio) = N3.frac (11880109616) 1099511627776 := root129_rdn_cert (11880109616 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11880109616 : Int) * 68719476736 = (742506851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082E2AtanRatio) = q11EdgeS000G002082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082E2AtanUp_exact : rup q11EdgeS000G002082E2AtanRatio = q11EdgeS000G002082E2AtanUp := by
  have hBridge1 : q11EdgeS000G002082E2AtanRatio = N3.frac (5488780775000000000) (507990117890765729129) := rfl
  have hInt2 : 0 < (507990117890765729129 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11880109617 : Int)-1) * 507990117890765729129 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38805230171315795535 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (11880109617 : Int) * 507990117890765729129 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 469184887719449933593 rfl
  have hBridge5 : (rup q11EdgeS000G002082E2AtanRatio) = N3.frac (11880109617) 1099511627776 := root129_rup_cert (11880109617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082E2AtanUp = N3.frac (11880109617) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11880109617 : Int) * 1099511627776 = (11880109617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082E2AtanRatio) = q11EdgeS000G002082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082E2AtanH0 : Rat := ((8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G002082E2AtanH1 : Rat := ((574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G002082E2AtanH2 : Rat := ((72975332769162037024869283591182301674977080162891928265096429290173 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G002082E2AtanH3 : Rat := ((2207573322901882536597453027163546907631257455 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G002082E2AtanH4 : Rat := ((51941069463752059924847 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G002082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082E2AtanP1 : Rat := ((551316423781936201 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G002082E2AtanP2 : Rat := ((303949799131703468310482268434312401 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G002082E2AtanP3 : Rat := ((167572516266528613273386246307353316841250079885128601 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G002082E2AtanP4 : Rat := ((92385480392202886458493713732356805081325783826329758754638197662384801 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G002082E2AtanP5 : Rat := ((50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G002082E2AtanP6 : Rat := ((28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G002082E2AtanH6_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 6 0 = q11EdgeS000G002082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082E2AtanH5_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 5 1 = q11EdgeS000G002082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-551316423781936201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH6)) = q11EdgeS000G002082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E2AtanDown ^ 2) 5 0 q11EdgeS000G002082E2AtanH6 q11EdgeS000G002082E2AtanH5 q11EdgeS000G002082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9dcebe16ed28f99b : q11EdgeS000G002082E2AtanH4 = N3.frac (51941069463752059924847) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanH4_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 4 2 = q11EdgeS000G002082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH4 = N3.frac (51941069463752059924847) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9dcebe16ed28f99b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-551316423781936201 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-551316423781936201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH5) = N3.frac (-551316423781936201) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-551316423781936201 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51941069463752059924847 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH5)) = N3.frac (51941069463752059924847) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51941069463752059924847 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51941069463752059924847 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH5)) = q11EdgeS000G002082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E2AtanDown ^ 2) 4 1 q11EdgeS000G002082E2AtanH5 q11EdgeS000G002082E2AtanH4 q11EdgeS000G002082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_edd7dee793e420af : q11EdgeS000G002082E2AtanH3 = N3.frac (2207573322901882536597453027163546907631257455) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanH3_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 3 3 = q11EdgeS000G002082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH3 = N3.frac (2207573322901882536597453027163546907631257455) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_edd7dee793e420af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E2AtanH4 = N3.frac (51941069463752059924847) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9dcebe16ed28f99b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-551316423781936201 : Int) * (51941069463752059924847 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-28635964664164916369011689805840208686247 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH4) = N3.frac (-28635964664164916369011689805840208686247) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-28635964664164916369011689805840208686247 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207573322901882536597453027163546907631257455 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH4)) = N3.frac (2207573322901882536597453027163546907631257455) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207573322901882536597453027163546907631257455 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207573322901882536597453027163546907631257455 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH4)) = q11EdgeS000G002082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E2AtanDown ^ 2) 3 2 q11EdgeS000G002082E2AtanH4 q11EdgeS000G002082E2AtanH3 q11EdgeS000G002082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3325f777b1cd04c4 : q11EdgeS000G002082E2AtanH2 = N3.frac (72975332769162037024869283591182301674977080162891928265096429290173) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanH2_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 2 4 = q11EdgeS000G002082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH2 = N3.frac (72975332769162037024869283591182301674977080162891928265096429290173) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3325f777b1cd04c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E2AtanH3 = N3.frac (2207573322901882536597453027163546907631257455) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_edd7dee793e420af
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-551316423781936201 : Int) * (2207573322901882536597453027163546907631257455 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-1217071429618671357581918720261584403444189937721166828215628455 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH3) = N3.frac (-1217071429618671357581918720261584403444189937721166828215628455) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-1217071429618671357581918720261584403444189937721166828215628455 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72975332769162037024869283591182301674977080162891928265096429290173 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH3)) = N3.frac (72975332769162037024869283591182301674977080162891928265096429290173) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72975332769162037024869283591182301674977080162891928265096429290173 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72975332769162037024869283591182301674977080162891928265096429290173 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH3)) = q11EdgeS000G002082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E2AtanDown ^ 2) 2 3 q11EdgeS000G002082E2AtanH3 q11EdgeS000G002082E2AtanH2 q11EdgeS000G002082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_83cafbb943b97584 : q11EdgeS000G002082E2AtanH1 = N3.frac (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanH1_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 1 5 = q11EdgeS000G002082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH1 = N3.frac (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_83cafbb943b97584
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E2AtanH2 = N3.frac (72975332769162037024869283591182301674977080162891928265096429290173) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3325f777b1cd04c4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-551316423781936201 : Int) * (72975332769162037024869283591182301674977080162891928265096429290173 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-40232499486591153432173868656710851033235998512557350051329734707504630229002002252773 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH2) = N3.frac (-40232499486591153432173868656710851033235998512557350051329734707504630229002002252773) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-40232499486591153432173868656710851033235998512557350051329734707504630229002002252773 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH2)) = N3.frac (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH2)) = q11EdgeS000G002082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E2AtanDown ^ 2) 1 4 q11EdgeS000G002082E2AtanH2 q11EdgeS000G002082E2AtanH1 q11EdgeS000G002082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7a3c4cccd494de80 : q11EdgeS000G002082E2AtanH0 = N3.frac (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanH0_exact : hsum (-q11EdgeS000G002082E2AtanDown ^ 2) 0 6 = q11EdgeS000G002082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge8 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (-551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082E2AtanH0 = N3.frac (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7a3c4cccd494de80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082E2AtanH1 = N3.frac (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_83cafbb943b97584
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-551316423781936201 : Int) * (574368105553816980536034322740921359464993618172424056293684563576891714419247046738426907 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-316658569888336026138105716228389941554181430348461130237974640620821873387614482722506296021308637375760307 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH1) = N3.frac (-316658569888336026138105716228389941554181430348461130237974640620821873387614482722506296021308637375760307) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-316658569888336026138105716228389941554181430348461130237974640620821873387614482722506296021308637375760307 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH1)) = N3.frac (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082E2AtanDown ^ 2)) * q11EdgeS000G002082E2AtanH1)) = q11EdgeS000G002082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082E2AtanDown ^ 2) 0 5 q11EdgeS000G002082E2AtanH1 q11EdgeS000G002082E2AtanH0 q11EdgeS000G002082E2AtanH1_exact hBridge33
theorem q11EdgeS000G002082E2AtanP0_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85c941ea61523081 : q11EdgeS000G002082E2AtanP1 = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanP1_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP1 = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_85c941ea61523081
  have hBridge2 : q11EdgeS000G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge10 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (551316423781936201 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E2AtanP0 * (q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551316423781936201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (551316423781936201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E2AtanP0 * (q11EdgeS000G002082E2AtanDown ^ 2)) = q11EdgeS000G002082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2AtanDown ^ 2) 0 q11EdgeS000G002082E2AtanP0 q11EdgeS000G002082E2AtanP1 q11EdgeS000G002082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d81eb816042338df : q11EdgeS000G002082E2AtanP2 = N3.frac (303949799131703468310482268434312401) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanP2_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP2 = N3.frac (303949799131703468310482268434312401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d81eb816042338df
  have hBridge2 : q11EdgeS000G002082E2AtanP1 = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_85c941ea61523081
  have hBridge3 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge10 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551316423781936201 : Int) * (551316423781936201 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (303949799131703468310482268434312401 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E2AtanP1 * (q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (303949799131703468310482268434312401) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303949799131703468310482268434312401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (303949799131703468310482268434312401 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E2AtanP1 * (q11EdgeS000G002082E2AtanDown ^ 2)) = q11EdgeS000G002082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2AtanDown ^ 2) 1 q11EdgeS000G002082E2AtanP1 q11EdgeS000G002082E2AtanP2 q11EdgeS000G002082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9d5169c9db2587f5 : q11EdgeS000G002082E2AtanP3 = N3.frac (167572516266528613273386246307353316841250079885128601) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanP3_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP3 = N3.frac (167572516266528613273386246307353316841250079885128601) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9d5169c9db2587f5
  have hBridge2 : q11EdgeS000G002082E2AtanP2 = N3.frac (303949799131703468310482268434312401) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_d81eb816042338df
  have hBridge3 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge10 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303949799131703468310482268434312401 : Int) * (551316423781936201 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (167572516266528613273386246307353316841250079885128601 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E2AtanP2 * (q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (167572516266528613273386246307353316841250079885128601) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167572516266528613273386246307353316841250079885128601 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (167572516266528613273386246307353316841250079885128601 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E2AtanP2 * (q11EdgeS000G002082E2AtanDown ^ 2)) = q11EdgeS000G002082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2AtanDown ^ 2) 2 q11EdgeS000G002082E2AtanP2 q11EdgeS000G002082E2AtanP3 q11EdgeS000G002082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82e93b204521056e : q11EdgeS000G002082E2AtanP4 = N3.frac (92385480392202886458493713732356805081325783826329758754638197662384801) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanP4_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP4 = N3.frac (92385480392202886458493713732356805081325783826329758754638197662384801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_82e93b204521056e
  have hBridge2 : q11EdgeS000G002082E2AtanP3 = N3.frac (167572516266528613273386246307353316841250079885128601) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9d5169c9db2587f5
  have hBridge3 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge10 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167572516266528613273386246307353316841250079885128601 : Int) * (551316423781936201 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (92385480392202886458493713732356805081325783826329758754638197662384801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E2AtanP3 * (q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (92385480392202886458493713732356805081325783826329758754638197662384801) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92385480392202886458493713732356805081325783826329758754638197662384801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (92385480392202886458493713732356805081325783826329758754638197662384801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E2AtanP3 * (q11EdgeS000G002082E2AtanDown ^ 2)) = q11EdgeS000G002082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2AtanDown ^ 2) 3 q11EdgeS000G002082E2AtanP3 q11EdgeS000G002082E2AtanP4 q11EdgeS000G002082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43cadf27a232020c : q11EdgeS000G002082E2AtanP5 = N3.frac (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanP5_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP5 = N3.frac (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_43cadf27a232020c
  have hBridge2 : q11EdgeS000G002082E2AtanP4 = N3.frac (92385480392202886458493713732356805081325783826329758754638197662384801) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_82e93b204521056e
  have hBridge3 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge10 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92385480392202886458493713732356805081325783826329758754638197662384801 : Int) * (551316423781936201 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E2AtanP4 * (q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E2AtanP4 * (q11EdgeS000G002082E2AtanDown ^ 2)) = q11EdgeS000G002082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2AtanDown ^ 2) 4 q11EdgeS000G002082E2AtanP4 q11EdgeS000G002082E2AtanP5 q11EdgeS000G002082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_deb407830bec1a66 : q11EdgeS000G002082E2AtanP6 = N3.frac (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanP6_exact : (q11EdgeS000G002082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G002082E2AtanP6 = N3.frac (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_deb407830bec1a66
  have hBridge2 : q11EdgeS000G002082E2AtanP5 = N3.frac (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_43cadf27a232020c
  have hBridge3 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (742506851 : Int) * (742506851 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (551316423781936201 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082E2AtanDown ^ 2) = (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanDown) := pow_two q11EdgeS000G002082E2AtanDown
  have hBridge10 : (q11EdgeS000G002082E2AtanDown ^ 2) = N3.frac (551316423781936201) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50933632659205484018011007281497851835405366178592755263567601128241233546499074894081001 : Int) * (551316423781936201 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082E2AtanP5 * (q11EdgeS000G002082E2AtanDown ^ 2)) = N3.frac (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082E2AtanP5 * (q11EdgeS000G002082E2AtanDown ^ 2)) = q11EdgeS000G002082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082E2AtanDown ^ 2) 5 q11EdgeS000G002082E2AtanP5 q11EdgeS000G002082E2AtanP6 q11EdgeS000G002082E2AtanP5_exact hBridge19
def q11EdgeS000G002082E2AtanSeries : QI := ⟨((370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Rat) / (45045 * 2 ^ 468)), ((370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G002082E2AtanShifted : QI := ⟨((370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Rat) / (45045 * 2 ^ 468)), ((370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G002082E2AtanPositive : QI := ⟨((1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017 : Rat) / (859165191650390625 * 2 ^ 468)), ((1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G002082E2AtanValue : QI := ⟨((1715229178847 : Rat) / 1099511627776), ((1715229178849 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e8af4e1070fc353d : q11EdgeS000G002082E2AtanSeries.lo = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32d9bb223e59ceef : q11EdgeS000G002082E2AtanSeries.hi = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanSeries_exact : atser q11EdgeS000G002082E2AtanRatio = q11EdgeS000G002082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082E2AtanRatio q11EdgeS000G002082E2AtanDown q11EdgeS000G002082E2AtanUp q11EdgeS000G002082E2AtanH0 q11EdgeS000G002082E2AtanP6 q11EdgeS000G002082E2AtanSeries
    q11EdgeS000G002082E2AtanDown_exact q11EdgeS000G002082E2AtanUp_exact q11EdgeS000G002082E2AtanH0_exact q11EdgeS000G002082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2AtanDown = N3.frac (742506851) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G002082E2AtanUp = N3.frac (11880109617) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082E2AtanH0 = N3.frac (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7a3c4cccd494de80
  have hBridge7 : q11EdgeS000G002082E2AtanP6 = N3.frac (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_deb407830bec1a66
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (742506851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742506851 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (742506851 : Int) * (8137383390741443798610912162158824409915185850536979890870525241718483450148730642118994523107202247368278931533 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (6042062916839131990100066563762150074468057822961969597820597345944404975065549470726982590638575476113543826742212432583 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanH0) = N3.frac (6042062916839131990100066563762150074468057822961969597820597345944404975065549470726982590638575476113543826742212432583) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (742506851 : Int) * (28080548207895996695462159960472092365957439090424686330327218649629524892863738114317084816271598308217201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) = N3.frac (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) / (13 : Rat)) = N3.frac (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((6042062916839131990100066563762150074468057822961969597820597345944404975065549470726982590638575476113543826742212432583 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanH0) - ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) / (13 : Rat))) = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((6042062916839131990100066563762150074468057822961969597820597345944404975065549470726982590638575476113543826742212432583 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (20849999424198549841854014381908417776028197699055538099794008919124890844826366559350256662429738020571281338544051 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (370926860276319378102522876625093206025425957526428824742216718587393975405520773786595949809139886913114434633365286461011819854254961422474699 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanH0) + ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) / (13 : Rat))) = N3.frac (370926860276319378102522876625093206025425957526428824742216718587393975405520773786595949809139886913114434633365286461011819854254961422474699) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11880109617 : Int) * 68719476736 - (742506851 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G002082E2AtanUp - q11EdgeS000G002082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((370926860276319378102522876625093206025425957526428824742216718587393975405520773786595949809139886913114434633365286461011819854254961422474699 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanH0) + ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G002082E2AtanUp - q11EdgeS000G002082E2AtanDown)) = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082E2AtanSeries.lo = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8af4e1070fc353d
  have hBridge52 : q11EdgeS000G002082E2AtanSeries.hi = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_32d9bb223e59ceef
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanH0) - ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) / (13 : Rat))) = q11EdgeS000G002082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanH0) + ((q11EdgeS000G002082E2AtanDown * q11EdgeS000G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G002082E2AtanUp - q11EdgeS000G002082E2AtanDown)) = q11EdgeS000G002082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e960cda9ae4e4d01 : q11EdgeS000G002082E2AtanShifted.lo = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82527f0027fc8b28 : q11EdgeS000G002082E2AtanShifted.hi = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanShifted_exact : atanS q11EdgeS000G002082E2AtanReduced = q11EdgeS000G002082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082E2AtanReduced q11EdgeS000G002082E2AtanRatio q11EdgeS000G002082E2AtanIndex q11EdgeS000G002082E2AtanSeries q11EdgeS000G002082E2AtanShifted
    q11EdgeS000G002082E2AtanIndex_exact q11EdgeS000G002082E2AtanRatio_exact q11EdgeS000G002082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2AtanSeries.lo = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8af4e1070fc353d
  have hBridge5 : q11EdgeS000G002082E2AtanSeries.hi = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_32d9bb223e59ceef
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082E2AtanSeries.lo) = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082E2AtanSeries.hi) = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082E2AtanShifted.lo = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e960cda9ae4e4d01
  have hBridge17 : q11EdgeS000G002082E2AtanShifted.hi = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82527f0027fc8b28
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082E2AtanSeries.lo) = q11EdgeS000G002082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082E2AtanSeries.hi) = q11EdgeS000G002082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_61536291e3a92473 : q11EdgeS000G002082E2AtanPositive.lo = N3.frac (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07356617f7e3f225 : q11EdgeS000G002082E2AtanPositive.hi = N3.frac (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082E2AtanPositive_exact : atanP q11EdgeS000G002082E2AtanMagnitude = q11EdgeS000G002082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082E2AtanMagnitude q11EdgeS000G002082E2AtanReduced q11EdgeS000G002082E2AtanShifted q11EdgeS000G002082E2AtanPositive
    q11EdgeS000G002082E2AtanReduced_exact q11EdgeS000G002082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2AtanMagnitude = N3.frac (507990117890765729129) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (507990117890765729129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502501337115765729128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082E2AtanShifted.lo = N3.frac (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e960cda9ae4e4d01
  have hBridge24 : q11EdgeS000G002082E2AtanShifted.hi = N3.frac (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82527f0027fc8b28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (370926860307543104695440902962520622756607258881752401757292632994532538582717177989122051356598798693854676457214533235450925827513996657270219 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082E2AtanShifted.hi) = N3.frac (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (370926860276319378102522732134597196329475553478109158116881530711983920950641742214114140273646332266394178336086615822927337295275285312201269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082E2AtanShifted.lo) = N3.frac (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082E2AtanPositive.lo = N3.frac (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_61536291e3a92473
  have hBridge46 : q11EdgeS000G002082E2AtanPositive.hi = N3.frac (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07356617f7e3f225
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082E2AtanShifted.hi) = q11EdgeS000G002082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082E2AtanShifted.lo) = q11EdgeS000G002082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082E2AtanValue_exact : atanI q11EdgeS000G002082E2AtanArgument = q11EdgeS000G002082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082E2AtanArgument q11EdgeS000G002082E2AtanMagnitude q11EdgeS000G002082E2AtanPositive q11EdgeS000G002082E2AtanValue
    q11EdgeS000G002082E2AtanMagnitude_exact q11EdgeS000G002082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2AtanArgument = N3.frac (507990117890765729129) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (507990117890765729129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507990117890765729129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082E2AtanPositive.lo = N3.frac (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_61536291e3a92473
  have hBridge10 : q11EdgeS000G002082E2AtanPositive.hi = N3.frac (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07356617f7e3f225
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715229178847 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30274106235525686049955339556103673849689800206321856173449165477384216512021879400082895184126359794188124836396953484379160967507410711627819506099596296192 rfl
  have hInt13 : (1021496714105901087612304605479215386857690480024744832308773105815693166239849834190624418995473773289201057805267207093003480268734624487362555849340813274017 : Int) * 1099511627776 < ((1715229178847 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 624534900482386561645930478970199611149505701636882984334145354964453718149338309724482622403903236419502830878688246215942161639711532878772180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G002082E2AtanPositive.lo) = N3.frac (1715229178847) 1099511627776 := root129_rdn_cert (1715229178847 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715229178849 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30274109835379300529269290417073100087555967039478700816765443234507491020872269073367050701884372497565605223295186436184908112760477475750464283618725330943 rfl
  have hInt17 : (1021496714106496632937861788231538228782112210016951453325909492838049842481573815928556873574384983765987301266184190657043957838833768582503203409337357210719 : Int) * 1099511627776 ≤ (1715229178849 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 624534896882532947166616528109230184911639534803726139690829077207330443640487920051198466886145223716125350491790013264136414494458466114649535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G002082E2AtanPositive.hi) = N3.frac (1715229178849) 1099511627776 := root129_rup_cert (1715229178849 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082E2AtanValue.lo = N3.frac (1715229178847) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082E2AtanValue.hi = N3.frac (1715229178849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715229178847 : Int) * 1099511627776 = (1715229178847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082E2AtanPositive.lo) = q11EdgeS000G002082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715229178849 : Int) * 1099511627776 = (1715229178849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082E2AtanPositive.hi) = q11EdgeS000G002082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082E2 : EV := ⟨⟨((-210404607273 : Rat) / 274877906944), ((-210404607271 : Rat) / 274877906944)⟩, ⟨((-1979961271585 : Rat) / 2199023255552), ((-1979961271553 : Rat) / 2199023255552)⟩, ⟨((1715229178847 : Rat) / 1099511627776), ((1715229178849 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082E2AtU_exact : edge q11EdgeS000G002082E2U q11EdgeS000G002082Y = q11EdgeS000G002082E2 := by
  refine q11Edge082_exact q11EdgeS000G002082E2U q11EdgeS000G002082Y q11EdgeS000G002082E2LogArgument q11EdgeS000G002082E2AtanArgument q11EdgeS000G002082E2LogValue q11EdgeS000G002082E2AtanValue q11EdgeS000G002082E2
    q11EdgeS000G002082E2LogArgument_exact q11EdgeS000G002082E2AtanArgument_exact q11EdgeS000G002082E2LogValue_exact q11EdgeS000G002082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082E2U = N3.frac (507990117890765729129) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (507990117890765729129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507990117890765729129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082E2LogValue.lo = N3.frac (-1979961271585) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082E2LogValue.hi = N3.frac (-1979961271553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1979961271585 : Int) * (2199023255552 : Int) = (-1979961271585 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) = N3.frac (-1979961271585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1979961271553 : Int) * (2199023255552 : Int) = (-1979961271553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) = N3.frac (-1979961271553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082E2AtanValue.lo = N3.frac (1715229178847) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082E2AtanValue.hi = N3.frac (1715229178849) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1979961271585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4178984527137 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4178984527137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507990117890765729129 : Int) * (-4178984527137 : Int) * (2748789175936149226496416808960000 : Int) = (-2122882842604010504362999091873673 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2122882842604010504362999091873673) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1715229178847 : Int) * (4294983087400233166400651264 : Int) = (29420365442420157082578125 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.lo) = N3.frac (29420365442420157082578125) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2122882842604010504362999091873673 : Int) * 4294983087400233166400651264 + (29420365442420157082578125 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (-2104053808720861603830149091873673 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.lo)) = N3.frac (-2104053808720861603830149091873673) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1979961271553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4178984527105 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4178984527105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507990117890765729129 : Int) * (-4178984527105 : Int) * (549757835187229845299283361792000 : Int) = (-424576568517550964118098917708309 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) - (1 : Rat))) = N3.frac (-424576568517550964118098917708309) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1715229178849 : Int) * (4294983087400233166400651264 : Int) = (29420365442454461962421875 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.hi) = N3.frac (29420365442454461962421875) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-424576568517550964118098917708309 : Int) * 4294983087400233166400651264 + (29420365442454461962421875 : Int) * 549757835187229845299283361792000) * (549757835187229845299283361792000 : Int) = (-420810761740916792986908917708309 : Int) * 549757835187229845299283361792000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.hi)) = N3.frac (-420810761740916792986908917708309) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-841618429092 : Int) * 2748789175936149226496416808960000 ≤ (-2104053808720861603830149091873673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508034063099953492988296274378752 rfl
  have hInt80 : (-2104053808720861603830149091873673 : Int) * 1099511627776 < ((-841618429092 : Int)+1) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1240755112836195733508120534581247 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.lo))) = N3.frac (-841618429092) 1099511627776 := root129_rdn_cert (-841618429092 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549757835187229845299283361792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-841618429084 : Int)-1) * 549757835187229845299283361792000 < (-420810761740916792986908917708309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32792614000589459547490369929215 rfl
  have hInt84 : (-420810761740916792986908917708309 : Int) * 1099511627776 ≤ (-841618429084 : Int) * 549757835187229845299283361792000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516965221186640385751792991862784 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.hi))) = N3.frac (-841618429084) 1099511627776 := root129_rup_cert (-841618429084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082E2.g.lo = N3.frac (-210404607273) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-841618429092 : Int) * 274877906944 = (-210404607273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.lo))) = q11EdgeS000G002082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082E2.g.hi = N3.frac (-210404607271) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-841618429084 : Int) * 274877906944 = (-210404607271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082E2AtanValue.hi))) = q11EdgeS000G002082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082E2.l.lo = N3.frac (-1979961271585) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1979961271585 : Int) * 2199023255552 = (-1979961271585 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.lo) = q11EdgeS000G002082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082E2.l.hi = N3.frac (-1979961271553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1979961271553 : Int) * 2199023255552 = (-1979961271553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082E2LogValue.hi) = q11EdgeS000G002082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082E2.a.lo = N3.frac (1715229178847) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715229178847 : Int) * 1099511627776 = (1715229178847 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082E2AtanValue.lo = q11EdgeS000G002082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082E2.a.hi = N3.frac (1715229178849) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715229178849 : Int) * 1099511627776 = (1715229178849 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082E2AtanValue.hi = q11EdgeS000G002082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082E2_exact : edge (q11EdgeS000G002082X - 2) q11EdgeS000G002082Y = q11EdgeS000G002082E2 := by
  rw [q11EdgeS000G002082E2U_exact]
  exact q11EdgeS000G002082E2AtU_exact

end Li2Lean.P0.Q11Data
end
