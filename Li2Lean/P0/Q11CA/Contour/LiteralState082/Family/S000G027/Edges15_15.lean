/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082E2U : Rat := ((126700978148498335969 : Rat) / 312639066994466405000)
def q11EdgeS000G027082E2LogArgument : Rat := ((16281038246811651088247761149561999168961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082E2AtanArgument : Rat := ((126700978148498335969 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082E2U_exact : q11EdgeS000G027082X - 2 = q11EdgeS000G027082E2U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 1 - (2 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (126700978148498335969 : Int) * 312639066994466405000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082X - (2 : Rat)) = N3.frac (126700978148498335969) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082E2U = N3.frac (126700978148498335969) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126700978148498335969 : Int) * 312639066994466405000 = (126700978148498335969 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X - (2 : Rat)) = q11EdgeS000G027082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082E2LogArgument_exact : q11EdgeS000G027082E2U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082E2LogArgument := by
  have hBridge1 : q11EdgeS000G027082E2U = N3.frac (126700978148498335969) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126700978148498335969 : Int) * (126700978148498335969 : Int) * (97743186211170453044118890673624025000000 : Int) = (16053137863786252819341511149561999168961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082E2U * q11EdgeS000G027082E2U) = N3.frac (16053137863786252819341511149561999168961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2U ^ 2) = (q11EdgeS000G027082E2U * q11EdgeS000G027082E2U) := pow_two q11EdgeS000G027082E2U
  have hBridge8 : (q11EdgeS000G027082E2U ^ 2) = N3.frac (16053137863786252819341511149561999168961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16053137863786252819341511149561999168961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (16281038246811651088247761149561999168961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082E2U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (16281038246811651088247761149561999168961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082E2LogArgument = N3.frac (16281038246811651088247761149561999168961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16281038246811651088247761149561999168961 : Int) * 97743186211170453044118890673624025000000 = (16281038246811651088247761149561999168961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082E2U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082E2AtanArgument_exact : q11EdgeS000G027082E2U / q11EdgeS000G027082Y = q11EdgeS000G027082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G027082E2U = N3.frac (126700978148498335969) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126700978148498335969 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (126700978148498335969 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082E2U / q11EdgeS000G027082Y) = N3.frac (126700978148498335969) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082E2AtanArgument = N3.frac (126700978148498335969) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126700978148498335969 : Int) * 15096369862500000000 = (126700978148498335969 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082E2U / q11EdgeS000G027082Y) = q11EdgeS000G027082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082E2LogK : Int := -3
def q11EdgeS000G027082E2LogDown : Rat := ((732580614917 : Rat) / 549755813888)
def q11EdgeS000G027082E2LogUp : Rat := ((1465161229835 : Rat) / 1099511627776)
def q11EdgeS000G027082E2LogY : Rat := ((182824801029 : Rat) / 1282336428805)
theorem q11EdgeS000G027082E2LogK_exact : logRed q11EdgeS000G027082E2LogArgument = q11EdgeS000G027082E2LogK := by
  have hBridge1 : q11EdgeS000G027082E2LogArgument = N3.frac (16281038246811651088247761149561999168961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10322903662761591197189920731322664136641 : Int) * 16281038246811651088247761149561999168961 + (-1719481386543609135635087805253633860502 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082E2LogArgument.num = (16281038246811651088247761149561999168961 : Int) ∧ q11EdgeS000G027082E2LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (10322903662761591197189920731322664136641) (-1719481386543609135635087805253633860502) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16281038246811651088247761149561999168961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16281038246811651088247761149561999168961 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16281038246811651088247761149561999168961 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12217898276396306630514861334203003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16281038246811651088247761149561999168961 : Int) * 8 * (12217898276396306630514861334203003125000 : Int) = (16281038246811651088247761149561999168961 : Int) * 97743186211170453044118890673624025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G027082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16281038246811651088247761149561999168961) (12217898276396306630514861334203003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (12217898276396306630514861334203003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217898276396306630514861334203003124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (16281038246811651088247761149561999168961 : Int) * 3 ≤ (4 : Int) * 12217898276396306630514861334203003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28478365150273257316161888126014993117 rfl
  have hBridge43 : (q11EdgeS000G027082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (12217898276396306630514861334203003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217898276396306630514861334203003124999 rfl
  have hInt46 : (2 : Int) * 12217898276396306630514861334203003125000 ≤ (16281038246811651088247761149561999168961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24407318187642340003713560780279991256883 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G027082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16281038246811651088247761149561999168961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G027082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G027082E2LogDown_exact : rdn (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK) = q11EdgeS000G027082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G027082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G027082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G027082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G027082E2LogArgument = N3.frac (16281038246811651088247761149561999168961) (97743186211170453044118890673624025000000) := rfl
  have hInt11 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12217898276396306630514861334203003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16281038246811651088247761149561999168961 : Int) * 8 * (12217898276396306630514861334203003125000 : Int) = (16281038246811651088247761149561999168961 : Int) * 97743186211170453044118890673624025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK) = N3.frac (16281038246811651088247761149561999168961) (12217898276396306630514861334203003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (12217898276396306630514861334203003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1465161229834 : Int) * 12217898276396306630514861334203003125000 ≤ (16281038246811651088247761149561999168961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3670253780934820107720548855923133410736 rfl
  have hInt19 : (16281038246811651088247761149561999168961 : Int) * 1099511627776 < ((1465161229834 : Int)+1) * 12217898276396306630514861334203003125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8547644495461486522794312478279869714263 rfl
  have hBridge20 : (rdn (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK)) = N3.frac (1465161229834) 1099511627776 := root129_rdn_cert (1465161229834 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G027082E2LogDown = N3.frac (732580614917) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1465161229834 : Int) * 549755813888 = (732580614917 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK)) = q11EdgeS000G027082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G027082E2LogUp_exact : rup (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK) = q11EdgeS000G027082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G027082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G027082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G027082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G027082E2LogArgument = N3.frac (16281038246811651088247761149561999168961) (97743186211170453044118890673624025000000) := rfl
  have hInt18 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12217898276396306630514861334203003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16281038246811651088247761149561999168961 : Int) * 8 * (12217898276396306630514861334203003125000 : Int) = (16281038246811651088247761149561999168961 : Int) * 97743186211170453044118890673624025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK) = N3.frac (16281038246811651088247761149561999168961) (12217898276396306630514861334203003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (12217898276396306630514861334203003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1465161229835 : Int)-1) * 12217898276396306630514861334203003125000 < (16281038246811651088247761149561999168961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3670253780934820107720548855923133410735 rfl
  have hInt26 : (16281038246811651088247761149561999168961 : Int) * 1099511627776 ≤ (1465161229835 : Int) * 12217898276396306630514861334203003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8547644495461486522794312478279869714264 rfl
  have hBridge27 : (rup (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK)) = N3.frac (1465161229835) 1099511627776 := root129_rup_cert (1465161229835 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G027082E2LogUp = N3.frac (1465161229835) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1465161229835 : Int) * 1099511627776 = (1465161229835 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G027082E2LogArgument / pow2z q11EdgeS000G027082E2LogK)) = q11EdgeS000G027082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G027082E2LogY_exact : logCoordinate q11EdgeS000G027082E2LogDown = q11EdgeS000G027082E2LogY := by
  have hBridge1 : q11EdgeS000G027082E2LogDown = N3.frac (732580614917) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732580614917 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182824801029 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082E2LogDown - (1 : Rat)) = N3.frac (182824801029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732580614917 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1282336428805 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082E2LogDown + (1 : Rat)) = N3.frac (1282336428805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182824801029 : Int) * 549755813888 * (1282336428805 : Int) = (182824801029 : Int) * 549755813888 * (1282336428805 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082E2LogDown - (1 : Rat)) / (q11EdgeS000G027082E2LogDown + (1 : Rat))) = N3.frac (182824801029) (1282336428805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082E2LogDown = ((q11EdgeS000G027082E2LogDown - (1 : Rat)) / (q11EdgeS000G027082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082E2LogDown = N3.frac (182824801029) (1282336428805) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt23 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182824801029 : Int) * 1282336428805 = (182824801029 : Int) * 1282336428805 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082E2LogDown = q11EdgeS000G027082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082E2LogH0 : Rat := ((932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732 : Rat) / 925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125)
def q11EdgeS000G027082E2LogH1 : Rat := ((569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781 : Rat) / 1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375)
def q11EdgeS000G027082E2LogH2 : Rat := ((69485260743177760604264115321293725154588821610472356682646252551684655072 : Rat) / 342375441145765427409700803601544549630147471368406272640804343331081203125)
def q11EdgeS000G027082E2LogH3 : Rat := ((30222148043443046998400927509177287180044053668167 : Rat) / 208208590887471509201648330102758148592314620848125)
def q11EdgeS000G027082E2LogH4 : Rat := ((18389078053885610126137844 : Rat) / 162794284947395722539074475)
def q11EdgeS000G027082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082E2LogP1 : Rat := ((33424907871293439458841 : Rat) / 1644386716640360833728025)
def q11EdgeS000G027082E2LogP2 : Rat := ((1117224466204454126396039149591026898933063281 : Rat) / 2704007673863266353268160131204651280419670400625)
def q11EdgeS000G027082E2LogP3 : Rat := ((37343124854438869967400357946502724566822309142930377240459047917321 : Rat) / 4446434300594356200125984462357721423768148978810471073257199264040015625)
def q11EdgeS000G027082E2LogP4 : Rat := ((1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961 : Rat) / 7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625)
def q11EdgeS000G027082E2LogP5 : Rat := ((41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201 : Rat) / 12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625)
def q11EdgeS000G027082E2LogP6 : Rat := ((1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041 : Rat) / 19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625)
theorem q11EdgeS000G027082E2LogH6_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 6 0 = q11EdgeS000G027082E2LogH6 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082E2LogH5_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 5 1 = q11EdgeS000G027082E2LogH5 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33424907871293439458841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1644386716640360833728025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH6)) = q11EdgeS000G027082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 5 0 q11EdgeS000G027082E2LogH6 q11EdgeS000G027082E2LogH5 q11EdgeS000G027082E2LogH6_exact hBridge32
theorem q11EdgeS000G027082E2LogH4_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 4 2 = q11EdgeS000G027082E2LogH4 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH4 = N3.frac (18389078053885610126137844) (162794284947395722539074475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18088253883043969171008275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33424907871293439458841 : Int) * (1 : Int) * (18088253883043969171008275 : Int) = (33424907871293439458841 : Int) * 1644386716640360833728025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH5) = N3.frac (33424907871293439458841) (18088253883043969171008275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18088253883043969171008275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162794284947395722539074475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18088253883043969171008275 + (33424907871293439458841 : Int) * 9) * (162794284947395722539074475 : Int) = (18389078053885610126137844 : Int) * 9 * 18088253883043969171008275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH5)) = N3.frac (18389078053885610126137844) (162794284947395722539074475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162794284947395722539074475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162794284947395722539074475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18389078053885610126137844 : Int) * 162794284947395722539074475 = (18389078053885610126137844 : Int) * 162794284947395722539074475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH5)) = q11EdgeS000G027082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 4 1 q11EdgeS000G027082E2LogH5 q11EdgeS000G027082E2LogH4 q11EdgeS000G027082E2LogH5_exact hBridge32
theorem q11EdgeS000G027082E2LogH3_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 3 3 = q11EdgeS000G027082E2LogH3 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH3 = N3.frac (30222148043443046998400927509177287180044053668167) (208208590887471509201648330102758148592314620848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E2LogH4 = N3.frac (18389078053885610126137844) (162794284947395722539074475) := rfl
  have hInt19 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162794284947395722539074475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29744084412495929885949761443251164084616374406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33424907871293439458841 : Int) * (18389078053885610126137844 : Int) * (29744084412495929885949761443251164084616374406875 : Int) = (68294804421016730350166580846589013632525608756 : Int) * 1644386716640360833728025 * 162794284947395722539074475 := rfl
  have hBridge23 : ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH4) = N3.frac (68294804421016730350166580846589013632525608756) (29744084412495929885949761443251164084616374406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29744084412495929885949761443251164084616374406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208208590887471509201648330102758148592314620848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29744084412495929885949761443251164084616374406875 + (68294804421016730350166580846589013632525608756 : Int) * 7) * (208208590887471509201648330102758148592314620848125 : Int) = (30222148043443046998400927509177287180044053668167 : Int) * 7 * 29744084412495929885949761443251164084616374406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH4)) = N3.frac (30222148043443046998400927509177287180044053668167) (208208590887471509201648330102758148592314620848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208208590887471509201648330102758148592314620848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208208590887471509201648330102758148592314620848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30222148043443046998400927509177287180044053668167 : Int) * 208208590887471509201648330102758148592314620848125 = (30222148043443046998400927509177287180044053668167 : Int) * 208208590887471509201648330102758148592314620848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH4)) = q11EdgeS000G027082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 3 2 q11EdgeS000G027082E2LogH4 q11EdgeS000G027082E2LogH3 q11EdgeS000G027082E2LogH4_exact hBridge32
theorem q11EdgeS000G027082E2LogH2_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 2 4 = q11EdgeS000G027082E2LogH2 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH2 = N3.frac (69485260743177760604264115321293725154588821610472356682646252551684655072) (342375441145765427409700803601544549630147471368406272640804343331081203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E2LogH3 = N3.frac (30222148043443046998400927509177287180044053668167) (208208590887471509201648330102758148592314620848125) := rfl
  have hInt19 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208208590887471509201648330102758148592314620848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33424907871293439458841 : Int) * (30222148043443046998400927509177287180044053668167 : Int) * (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) = (1010172514024675122323954600984815228559327336791102154485383885468414447 : Int) * 1644386716640360833728025 * 208208590887471509201648330102758148592314620848125 := rfl
  have hBridge23 : ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH3) = N3.frac (1010172514024675122323954600984815228559327336791102154485383885468414447) (342375441145765427409700803601544549630147471368406272640804343331081203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342375441145765427409700803601544549630147471368406272640804343331081203125 + (1010172514024675122323954600984815228559327336791102154485383885468414447 : Int) * 5) * (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) = (69485260743177760604264115321293725154588821610472356682646252551684655072 : Int) * 5 * 342375441145765427409700803601544549630147471368406272640804343331081203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH3)) = N3.frac (69485260743177760604264115321293725154588821610472356682646252551684655072) (342375441145765427409700803601544549630147471368406272640804343331081203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69485260743177760604264115321293725154588821610472356682646252551684655072 : Int) * 342375441145765427409700803601544549630147471368406272640804343331081203125 = (69485260743177760604264115321293725154588821610472356682646252551684655072 : Int) * 342375441145765427409700803601544549630147471368406272640804343331081203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH3)) = q11EdgeS000G027082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 2 3 q11EdgeS000G027082E2LogH3 q11EdgeS000G027082E2LogH2 q11EdgeS000G027082E2LogH3_exact hBridge32
theorem q11EdgeS000G027082E2LogH1_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 1 5 = q11EdgeS000G027082E2LogH1 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH1 = N3.frac (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781) (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E2LogH2 = N3.frac (69485260743177760604264115321293725154588821610472356682646252551684655072) (342375441145765427409700803601544549630147471368406272640804343331081203125) := rfl
  have hInt19 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342375441145765427409700803601544549630147471368406272640804343331081203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (562997627523980311424676995035727728659019110468983164244417305202407676060878423577377596030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33424907871293439458841 : Int) * (69485260743177760604264115321293725154588821610472356682646252551684655072 : Int) * (562997627523980311424676995035727728659019110468983164244417305202407676060878423577377596030078125 : Int) = (2322538438753519357283525207919943838979442642769863903790947070466803907950615832279211425891552 : Int) * 1644386716640360833728025 * 342375441145765427409700803601544549630147471368406272640804343331081203125 := rfl
  have hBridge23 : ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH2) = N3.frac (2322538438753519357283525207919943838979442642769863903790947070466803907950615832279211425891552) (562997627523980311424676995035727728659019110468983164244417305202407676060878423577377596030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (562997627523980311424676995035727728659019110468983164244417305202407676060878423577377596030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 562997627523980311424676995035727728659019110468983164244417305202407676060878423577377596030078125 + (2322538438753519357283525207919943838979442642769863903790947070466803907950615832279211425891552 : Int) * 3) * (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 : Int) = (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781 : Int) * 3 * 562997627523980311424676995035727728659019110468983164244417305202407676060878423577377596030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH2)) = N3.frac (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781) (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781 : Int) * 1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 = (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781 : Int) * 1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH2)) = q11EdgeS000G027082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 1 4 q11EdgeS000G027082E2LogH2 q11EdgeS000G027082E2LogH1 q11EdgeS000G027082E2LogH2_exact hBridge32
theorem q11EdgeS000G027082E2LogH0_exact : hsum (q11EdgeS000G027082E2LogY ^ 2) 0 6 = q11EdgeS000G027082E2LogH0 := by
  have hBridge1 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt2 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge6 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge8 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E2LogH0 = N3.frac (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732) (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E2LogH1 = N3.frac (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781) (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375) := rfl
  have hInt19 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33424907871293439458841 : Int) * (569965242840240869496527570659487560175957438397292755955790146413808087784730271074215230307752781 : Int) * (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) = (6350345243924814575595862544755988921804967448929024212366774124519417638921172597790026849969617544966435469647817595607 : Int) * 1644386716640360833728025 * 1688992882571940934274030985107183185977057331406949492733251915607223028182635270732132788090234375 := rfl
  have hBridge23 : ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH1) = N3.frac (6350345243924814575595862544755988921804967448929024212366774124519417638921172597790026849969617544966435469647817595607) (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 + (6350345243924814575595862544755988921804967448929024212366774124519417638921172597790026849969617544966435469647817595607 : Int) * 1) * (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) = (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732 : Int) * 1 * 925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH1)) = N3.frac (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732) (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732 : Int) * 925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 = (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732 : Int) * 925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082E2LogY ^ 2) * q11EdgeS000G027082E2LogH1)) = q11EdgeS000G027082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 0 5 q11EdgeS000G027082E2LogH1 q11EdgeS000G027082E2LogH0 q11EdgeS000G027082E2LogH1_exact hBridge32
theorem q11EdgeS000G027082E2LogP0_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082E2LogP0 := by
  have hBridge1 : q11EdgeS000G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082E2LogP1_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082E2LogP1 := by
  have hBridge1 : q11EdgeS000G027082E2LogP1 = N3.frac (33424907871293439458841) (1644386716640360833728025) := rfl
  have hBridge2 : q11EdgeS000G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt4 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge8 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge10 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33424907871293439458841 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1 * 1644386716640360833728025 := rfl
  have hBridge15 : (q11EdgeS000G027082E2LogP0 * (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33424907871293439458841 : Int) * 1644386716640360833728025 = (33424907871293439458841 : Int) * 1644386716640360833728025 := rfl
  have hBridge19 : (q11EdgeS000G027082E2LogP0 * (q11EdgeS000G027082E2LogY ^ 2)) = q11EdgeS000G027082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 0 q11EdgeS000G027082E2LogP0 q11EdgeS000G027082E2LogP1 q11EdgeS000G027082E2LogP0_exact hBridge19
theorem q11EdgeS000G027082E2LogP2_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082E2LogP2 := by
  have hBridge1 : q11EdgeS000G027082E2LogP2 = N3.frac (1117224466204454126396039149591026898933063281) (2704007673863266353268160131204651280419670400625) := rfl
  have hBridge2 : q11EdgeS000G027082E2LogP1 = N3.frac (33424907871293439458841) (1644386716640360833728025) := rfl
  have hBridge3 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt4 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge8 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge10 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge9.trans hBridge8
  have hInt11 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2704007673863266353268160131204651280419670400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33424907871293439458841 : Int) * (33424907871293439458841 : Int) * (2704007673863266353268160131204651280419670400625 : Int) = (1117224466204454126396039149591026898933063281 : Int) * 1644386716640360833728025 * 1644386716640360833728025 := rfl
  have hBridge15 : (q11EdgeS000G027082E2LogP1 * (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (1117224466204454126396039149591026898933063281) (2704007673863266353268160131204651280419670400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2704007673863266353268160131204651280419670400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2704007673863266353268160131204651280419670400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1117224466204454126396039149591026898933063281 : Int) * 2704007673863266353268160131204651280419670400625 = (1117224466204454126396039149591026898933063281 : Int) * 2704007673863266353268160131204651280419670400625 := rfl
  have hBridge19 : (q11EdgeS000G027082E2LogP1 * (q11EdgeS000G027082E2LogY ^ 2)) = q11EdgeS000G027082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 1 q11EdgeS000G027082E2LogP1 q11EdgeS000G027082E2LogP2 q11EdgeS000G027082E2LogP1_exact hBridge19
theorem q11EdgeS000G027082E2LogP3_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082E2LogP3 := by
  have hBridge1 : q11EdgeS000G027082E2LogP3 = N3.frac (37343124854438869967400357946502724566822309142930377240459047917321) (4446434300594356200125984462357721423768148978810471073257199264040015625) := rfl
  have hBridge2 : q11EdgeS000G027082E2LogP2 = N3.frac (1117224466204454126396039149591026898933063281) (2704007673863266353268160131204651280419670400625) := rfl
  have hBridge3 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt4 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge8 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge10 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge9.trans hBridge8
  have hInt11 : (2704007673863266353268160131204651280419670400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4446434300594356200125984462357721423768148978810471073257199264040015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1117224466204454126396039149591026898933063281 : Int) * (33424907871293439458841 : Int) * (4446434300594356200125984462357721423768148978810471073257199264040015625 : Int) = (37343124854438869967400357946502724566822309142930377240459047917321 : Int) * 2704007673863266353268160131204651280419670400625 * 1644386716640360833728025 := rfl
  have hBridge15 : (q11EdgeS000G027082E2LogP2 * (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (37343124854438869967400357946502724566822309142930377240459047917321) (4446434300594356200125984462357721423768148978810471073257199264040015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4446434300594356200125984462357721423768148978810471073257199264040015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4446434300594356200125984462357721423768148978810471073257199264040015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37343124854438869967400357946502724566822309142930377240459047917321 : Int) * 4446434300594356200125984462357721423768148978810471073257199264040015625 = (37343124854438869967400357946502724566822309142930377240459047917321 : Int) * 4446434300594356200125984462357721423768148978810471073257199264040015625 := rfl
  have hBridge19 : (q11EdgeS000G027082E2LogP2 * (q11EdgeS000G027082E2LogY ^ 2)) = q11EdgeS000G027082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 2 q11EdgeS000G027082E2LogP2 q11EdgeS000G027082E2LogP3 q11EdgeS000G027082E2LogP2_exact hBridge19
theorem q11EdgeS000G027082E2LogP4_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082E2LogP4 := by
  have hBridge1 : q11EdgeS000G027082E2LogP4 = N3.frac (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961) (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625) := rfl
  have hBridge2 : q11EdgeS000G027082E2LogP3 = N3.frac (37343124854438869967400357946502724566822309142930377240459047917321) (4446434300594356200125984462357721423768148978810471073257199264040015625) := rfl
  have hBridge3 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt4 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge8 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge10 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge9.trans hBridge8
  have hInt11 : (4446434300594356200125984462357721423768148978810471073257199264040015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37343124854438869967400357946502724566822309142930377240459047917321 : Int) * (33424907871293439458841 : Int) * (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 : Int) = (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961 : Int) * 4446434300594356200125984462357721423768148978810471073257199264040015625 * 1644386716640360833728025 := rfl
  have hBridge15 : (q11EdgeS000G027082E2LogP3 * (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961) (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961 : Int) * 7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 = (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961 : Int) * 7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 := rfl
  have hBridge19 : (q11EdgeS000G027082E2LogP3 * (q11EdgeS000G027082E2LogY ^ 2)) = q11EdgeS000G027082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 3 q11EdgeS000G027082E2LogP3 q11EdgeS000G027082E2LogP4 q11EdgeS000G027082E2LogP3_exact hBridge19
theorem q11EdgeS000G027082E2LogP5_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082E2LogP5 := by
  have hBridge1 : q11EdgeS000G027082E2LogP5 = N3.frac (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201) (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625) := rfl
  have hBridge2 : q11EdgeS000G027082E2LogP4 = N3.frac (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961) (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625) := rfl
  have hBridge3 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt4 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge8 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge10 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge9.trans hBridge8
  have hInt11 : (7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1248190507885827460410424176634225843643935519855349244767526386803209136084871762350484961 : Int) * (33424907871293439458841 : Int) * (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 : Int) = (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201 : Int) * 7311657500311432615904896039425035437130118317779002133044380587044255533258161345160748000390625 * 1644386716640360833728025 := rfl
  have hBridge15 : (q11EdgeS000G027082E2LogP4 * (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201) (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201 : Int) * 12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 = (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201 : Int) * 12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 := rfl
  have hBridge19 : (q11EdgeS000G027082E2LogP4 * (q11EdgeS000G027082E2LogY ^ 2)) = q11EdgeS000G027082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 4 q11EdgeS000G027082E2LogP4 q11EdgeS000G027082E2LogP5 q11EdgeS000G027082E2LogP4_exact hBridge19
theorem q11EdgeS000G027082E2LogP6_exact : (q11EdgeS000G027082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082E2LogP6 := by
  have hBridge1 : q11EdgeS000G027082E2LogP6 = N3.frac (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041) (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625) := rfl
  have hBridge2 : q11EdgeS000G027082E2LogP5 = N3.frac (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201) (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625) := rfl
  have hBridge3 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hInt4 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge8 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge10 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge9.trans hBridge8
  have hInt11 : (12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41720652731906750197984818105026361911352605907387392871321849984442416574576062026269258128987036296129748990201 : Int) * (33424907871293439458841 : Int) * (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 : Int) = (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041 : Int) * 12023192470135984749356337567599999557424798197941630850792018979909989909597540372591974434101716582681378513375009765625 * 1644386716640360833728025 := rfl
  have hBridge15 : (q11EdgeS000G027082E2LogP5 * (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041) (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041 : Int) * 19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 = (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041 : Int) * 19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 := rfl
  have hBridge19 : (q11EdgeS000G027082E2LogP5 * (q11EdgeS000G027082E2LogY ^ 2)) = q11EdgeS000G027082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2LogY ^ 2) 5 q11EdgeS000G027082E2LogP5 q11EdgeS000G027082E2LogP6 q11EdgeS000G027082E2LogP5_exact hBridge19
def q11EdgeS000G027082E2LogPositive : QI := ⟨((-1970701262767 : Rat) / 1099511627776), ((-15396103615 : Rat) / 8589934592)⟩
theorem q11EdgeS000G027082E2LogPositive_exact : logPos q11EdgeS000G027082E2LogArgument q11EdgeS000G027082E2LogK = q11EdgeS000G027082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082E2LogArgument q11EdgeS000G027082E2LogK q11EdgeS000G027082E2LogDown q11EdgeS000G027082E2LogUp q11EdgeS000G027082E2LogY q11EdgeS000G027082E2LogH0 q11EdgeS000G027082E2LogP6 q11EdgeS000G027082E2LogPositive
    q11EdgeS000G027082E2LogDown_exact q11EdgeS000G027082E2LogUp_exact q11EdgeS000G027082E2LogY_exact q11EdgeS000G027082E2LogH0_exact q11EdgeS000G027082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2LogDown = N3.frac (732580614917) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082E2LogUp = N3.frac (1465161229835) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082E2LogY = N3.frac (182824801029) (1282336428805) := rfl
  have hBridge7 : q11EdgeS000G027082E2LogH0 = N3.frac (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732) (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125) := rfl
  have hBridge8 : q11EdgeS000G027082E2LogP6 = N3.frac (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041) (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732580614917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732580614916 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1282336428805 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282336428804 rfl
  have hInt15 : (0 : Int) * 1282336428805 ≤ (182824801029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182824801029 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G027082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182824801029 : Int) * (932136165444395640276033855249955954843514428690434599723352235577588640677931781287372058275801794411432580999523569548732 : Int) * (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) = (170417608979306658296620948223340984505279234256419314729959130914354978123553453585099342024567655868711325784085822546542771219245228 : Int) * 1282336428805 * 925785820200470825700437992705199965921709461241505575510985461453069223039010608689582031425832176866466145529875751953125 := rfl
  have hBridge21 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0) = N3.frac (170417608979306658296620948223340984505279234256419314729959130914354978123553453585099342024567655868711325784085822546542771219245228) (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (170417608979306658296620948223340984505279234256419314729959130914354978123553453585099342024567655868711325784085822546542771219245228 : Int) * (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) = (340835217958613316593241896446681969010558468512838629459918261828709956247106907170198684049135311737422651568171645093085542438490456 : Int) * 1 * 1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) = N3.frac (340835217958613316593241896446681969010558468512838629459918261828709956247106907170198684049135311737422651568171645093085542438490456) (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25352788841754520145624080887197626663106055243567977881645756201087477144951971059972006558233810586787369566242254949503712633089459985336279423438720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182824801029 : Int) * (1394508973894210073290797560049370583546737076191500288122613890047577102117582041098801423360890823782994429966064445338476747651817041 : Int) * (25352788841754520145624080887197626663106055243567977881645756201087477144951971059972006558233810586787369566242254949503712633089459985336279423438720703125 : Int) = (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * 1282336428805 * 19770777989502021589668942562017062109602894510720121101103164414431990066911067316344379299327356588850525512964357518483756924598601250244140625 := rfl
  have hBridge31 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) = N3.frac (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189) (25352788841754520145624080887197626663106055243567977881645756201087477144951971059972006558233810586787369566242254949503712633089459985336279423438720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1282336428805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182824801029 : Int) * (182824801029 : Int) * (1644386716640360833728025 : Int) = (33424907871293439458841 : Int) * 1282336428805 * 1282336428805 := rfl
  have hBridge36 : (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) = N3.frac (33424907871293439458841) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G027082E2LogY ^ 2) = (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogY) := pow_two q11EdgeS000G027082E2LogY
  have hBridge38 : (q11EdgeS000G027082E2LogY ^ 2) = N3.frac (33424907871293439458841) (1644386716640360833728025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1644386716640360833728025 - (33424907871293439458841 : Int) * 1) * (1644386716640360833728025 : Int) = (1610961808769067394269184 : Int) * 1 * 1644386716640360833728025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2)) = N3.frac (1610961808769067394269184) (1644386716640360833728025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25352788841754520145624080887197626663106055243567977881645756201087477144951971059972006558233810586787369566242254949503712633089459985336279423438720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1644386716640360833728025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24837451042719418356428254144750036746916764261599380957110560243465317258443830456969757622554609987920405286845209110306694532578154778291129548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1610961808769067394269184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * 1644386716640360833728025 * (24837451042719418356428254144750036746916764261599380957110560243465317258443830456969757622554609987920405286845209110306694532578154778291129548800000000000 : Int) = (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * 25352788841754520145624080887197626663106055243567977881645756201087477144951971059972006558233810586787369566242254949503712633089459985336279423438720703125 * (1610961808769067394269184 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))) = N3.frac (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189) (24837451042719418356428254144750036746916764261599380957110560243465317258443830456969757622554609987920405286845209110306694532578154778291129548800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24837451042719418356428254144750036746916764261599380957110560243465317258443830456969757622554609987920405286845209110306694532578154778291129548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * (12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 : Int) = (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * 1 * 24837451042719418356428254144750036746916764261599380957110560243465317258443830456969757622554609987920405286845209110306694532578154778291129548800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2)))) = N3.frac (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189) (12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G027082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G027082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G027082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G027082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1465161229835 : Int) * 549755813888 - (732580614917 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G027082E2LogUp - q11EdgeS000G027082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465161229834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732580614917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1465161229834 : Int) = (1 : Int) * 1099511627776 * (732580614917 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G027082E2LogUp - q11EdgeS000G027082E2LogDown) / q11EdgeS000G027082E2LogDown) = N3.frac (1) (1465161229834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (956241865144697606722487784572876414756295424071576166848756569373414714450087472593335668468352484534935603543540550746807739504258958964208487628800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((340835217958613316593241896446681969010558468512838629459918261828709956247106907170198684049135311737422651568171645093085542438490456 : Int) * 12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 - (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * 1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625) * (956241865144697606722487784572876414756295424071576166848756569373414714450087472593335668468352484534935603543540550746807739504258958964208487628800000000000 : Int) = (274536259587772301733489727099336362381674661076769521683544613346283442723740080422613594842672462920143382360877284607768989037792841859795163473959626244399 : Int) * 1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 * 12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) = N3.frac (274536259587772301733489727099336362381674661076769521683544613346283442723740080422613594842672462920143382360877284607768989037792841859795163473959626244399) (956241865144697606722487784572876414756295424071576166848756569373414714450087472593335668468352484534935603543540550746807739504258958964208487628800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G027082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (956241865144697606722487784572876414756295424071576166848756569373414714450087472593335668468352484534935603543540550746807739504258958964208487628800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((274536259587772301733489727099336362381674661076769521683544613346283442723740080422613594842672462920143382360877284607768989037792841859795163473959626244399 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 956241865144697606722487784572876414756295424071576166848756569373414714450087472593335668468352484534935603543540550746807739504258958964208487628800000000000) * (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 : Int) = (-16737429674682807164008925942371840917216688020923309763879486530585264256739069538276808183685651133591326046419363909768537301272621253368589971093555207870231673673 : Int) * 956241865144697606722487784572876414756295424071576166848756569373414714450087472593335668468352484534935603543540550746807739504258958964208487628800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogK : Rat) * L2.hi)) = N3.frac (-16737429674682807164008925942371840917216688020923309763879486530585264256739069538276808183685651133591326046419363909768537301272621253368589971093555207870231673673) (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((340835217958613316593241896446681969010558468512838629459918261828709956247106907170198684049135311737422651568171645093085542438490456 : Int) * 12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 + (254950825685363911944517571172744856353617827076888253277013056403339967038183351226472070756336857318317857732361007441198257947386493491136535189 : Int) * 1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625) * (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 : Int) = (54907251925406945777807153907758413668455473791045333410677080870188690681970887069298766186309832363323851677579646939710516836747474716738536694318930532701 : Int) * 1187168882514179587808289268289928765453452610749212821342253359686003773578300893147507922986698915908203332419214286194934316259765625 * 12418725521359709178214127072375018373458382130799690478555280121732658629221915228484878811277304993960202643422604555153347266289077389145564774400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) = N3.frac (54907251925406945777807153907758413668455473791045333410677080870188690681970887069298766186309832363323851677579646939710516836747474716738536694318930532701) (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465161229834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54907251925406945777807153907758413668455473791045333410677080870188690681970887069298766186309832363323851677579646939710516836747474716738536694318930532701 : Int) * 1465161229834 + (1 : Int) * 191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000) * (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 : Int) = (54907251925537476376852971957957642154215806946726414590157495260599157728442503351831921801831525471371947894842351258452500629930789332270154342958930532701 : Int) * 191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 * 1465161229834 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogUp - q11EdgeS000G027082E2LogDown) / q11EdgeS000G027082E2LogDown)) = N3.frac (54907251925537476376852971957957642154215806946726414590157495260599157728442503351831921801831525471371947894842351258452500629930789332270154342958930532701) (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G027082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54907251925537476376852971957957642154215806946726414590157495260599157728442503351831921801831525471371947894842351258452500629930789332270154342958930532701 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000) * (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 : Int) = (-16737429674293011459383497638798736022591963050116852922946754604521523295615839987059364254878664543215384990572298195529295886013912987218238101373361816307745096887 : Int) * 191248373028939521344497556914575282951259084814315233369751313874682942890017494518667133693670496906987120708708110149361547900851791792841697525760000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogUp - q11EdgeS000G027082E2LogDown) / q11EdgeS000G027082E2LogDown)) + ((q11EdgeS000G027082E2LogK : Rat) * L2.lo)) = N3.frac (-16737429674293011459383497638798736022591963050116852922946754604521523295615839987059364254878664543215384990572298195529295886013912987218238101373361816307745096887) (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1970701262767 : Int) * 9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 ≤ (-16737429674682807164008925942371840917216688020923309763879486530585264256739069538276808183685651133591326046419363909768537301272621253368589971093555207870231673673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2857284619133053214574027314723967177650569048224118248387253183696360926872650957207516270887487727202588966589694323220005434127115685667279315679526305566925258752 rfl
  have hInt114 : (-16737429674682807164008925942371840917216688020923309763879486530585264256739069538276808183685651133591326046419363909768537301272621253368589971093555207870231673673 : Int) * 1099511627776 < ((-1970701262767 : Int)+1) * 9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6481014845170634351075267456495529060203878452474867755995135189090892143928984517336777366498767004583891536765193867666788896969163210467569196320473694433074741247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogK : Rat) * L2.hi))) = N3.frac (-1970701262767) 1099511627776 := root129_rdn_cert (-1970701262767 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1970701262720 : Int)-1) * 9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 < (-16737429674293011459383497638798736022591963050116852922946754604521523295615839987059364254878664543215384990572298195529295886013912987218238101373361816307745096887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1880418953960991617553307541851445544067424641109548191784892532091576855195155816748492656774856167259831788693227528963756077778311894679169378067286365691799666687 rfl
  have hInt118 : (-16737429674293011459383497638798736022591963050116852922946754604521523295615839987059364254878664543215384990572298195529295886013912987218238101373361816307745096887 : Int) * 1099511627776 ≤ (-1970701262720 : Int) * 9338299464303687565649294771219496237854447500698986004382388372787253070801635474544293637386254731786480503354888190886794331096278896134848512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7457880510342695948095987229368050693787022859589437812597495840695676215606479657795800980611398564526648714661660661923038253317967001455679133932713634308200333312 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogUp - q11EdgeS000G027082E2LogDown) / q11EdgeS000G027082E2LogDown)) + ((q11EdgeS000G027082E2LogK : Rat) * L2.lo))) = N3.frac (-1970701262720) 1099511627776 := root129_rup_cert (-1970701262720 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G027082E2LogPositive.lo = N3.frac (-1970701262767) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G027082E2LogPositive.hi = N3.frac (-15396103615) (8589934592) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1970701262767 : Int) * 1099511627776 = (-1970701262767 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogK : Rat) * L2.hi))) = q11EdgeS000G027082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1970701262720 : Int) * 8589934592 = (-15396103615 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082E2LogY * q11EdgeS000G027082E2LogP6) / ((1 : Rat) - (q11EdgeS000G027082E2LogY ^ 2))))) + ((q11EdgeS000G027082E2LogUp - q11EdgeS000G027082E2LogDown) / q11EdgeS000G027082E2LogDown)) + ((q11EdgeS000G027082E2LogK : Rat) * L2.lo))) = q11EdgeS000G027082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G027082E2LogValue : QI := ⟨((-1970701262767 : Rat) / 1099511627776), ((-15396103615 : Rat) / 8589934592)⟩
theorem q11EdgeS000G027082E2LogValue_exact : logI q11EdgeS000G027082E2LogArgument = q11EdgeS000G027082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082E2LogArgument q11EdgeS000G027082E2LogK q11EdgeS000G027082E2LogPositive q11EdgeS000G027082E2LogValue q11EdgeS000G027082E2LogK_exact q11EdgeS000G027082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2LogArgument = N3.frac (16281038246811651088247761149561999168961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (16281038246811651088247761149561999168961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16281038246811651088247761149561999168960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082E2LogPositive.lo = N3.frac (-1970701262767) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082E2LogPositive.hi = N3.frac (-15396103615) (8589934592) := rfl
  have hBridge11 : q11EdgeS000G027082E2LogValue.lo = N3.frac (-1970701262767) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082E2LogValue.hi = N3.frac (-15396103615) (8589934592) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1970701262767 : Int) * 1099511627776 = (-1970701262767 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082E2LogPositive.lo = q11EdgeS000G027082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-15396103615 : Int) * 8589934592 = (-15396103615 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS000G027082E2LogPositive.hi = q11EdgeS000G027082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082E2AtanMagnitude : Rat := ((126700978148498335969 : Rat) / 15096369862500000000)
def q11EdgeS000G027082E2AtanReduced : Rat := ((15096369862500000000 : Rat) / 126700978148498335969)
def q11EdgeS000G027082E2AtanRatio : Rat := ((15096369862500000000 : Rat) / 126700978148498335969)
def q11EdgeS000G027082E2AtanDown : Rat := ((8187897621 : Rat) / 68719476736)
def q11EdgeS000G027082E2AtanUp : Rat := ((131006361937 : Rat) / 1099511627776)
def q11EdgeS000G027082E2AtanIndex : Nat := 0
theorem q11EdgeS000G027082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082E2AtanArgument = q11EdgeS000G027082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082E2AtanArgument = N3.frac (126700978148498335969) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (126700978148498335969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126700978148498335969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082E2AtanMagnitude = N3.frac (126700978148498335969) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126700978148498335969 : Int) * 15096369862500000000 = (126700978148498335969 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082E2AtanArgument = q11EdgeS000G027082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082E2AtanMagnitude = q11EdgeS000G027082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G027082E2AtanMagnitude = N3.frac (126700978148498335969) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (126700978148498335969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111604608285998335968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (126700978148498335969 : Int) = (15096369862500000000 : Int) * 1 * (126700978148498335969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082E2AtanMagnitude) = N3.frac (15096369862500000000) (126700978148498335969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082E2AtanReduced = N3.frac (15096369862500000000) (126700978148498335969) := rfl
  have hInt14 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 126700978148498335969 = (15096369862500000000 : Int) * 126700978148498335969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082E2AtanMagnitude) = q11EdgeS000G027082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082E2AtanIndex_exact : atIdx q11EdgeS000G027082E2AtanReduced = q11EdgeS000G027082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G027082E2AtanReduced = N3.frac (15096369862500000000) (126700978148498335969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (126700978148498335969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126700978148498335968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 126700978148498335969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5930019248498335968 rfl
  have hBridge13 : q11EdgeS000G027082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082E2AtanIndex]
theorem q11EdgeS000G027082E2AtanRatio_exact : (q11EdgeS000G027082E2AtanReduced - (q11EdgeS000G027082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082E2AtanReduced * ((q11EdgeS000G027082E2AtanIndex : Rat) / 4)) = q11EdgeS000G027082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G027082E2AtanReduced = N3.frac (15096369862500000000) (126700978148498335969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 126700978148498335969) * (126700978148498335969 : Int) = (15096369862500000000 : Int) * 126700978148498335969 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082E2AtanReduced - ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (126700978148498335969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 126700978148498335969 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082E2AtanReduced * ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082E2AtanReduced * ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (126700978148498335969 : Int) = (15096369862500000000 : Int) * 126700978148498335969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082E2AtanReduced - ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082E2AtanReduced * ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (126700978148498335969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082E2AtanRatio = N3.frac (15096369862500000000) (126700978148498335969) := rfl
  have hInt35 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (126700978148498335969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 126700978148498335969 = (15096369862500000000 : Int) * 126700978148498335969 := rfl
  have hBridge38 : ((q11EdgeS000G027082E2AtanReduced - ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082E2AtanReduced * ((q11EdgeS000G027082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082E2AtanDown_exact : rdn q11EdgeS000G027082E2AtanRatio = q11EdgeS000G027082E2AtanDown := by
  have hBridge1 : q11EdgeS000G027082E2AtanRatio = N3.frac (15096369862500000000) (126700978148498335969) := rfl
  have hInt2 : 0 < (126700978148498335969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131006361936 : Int) * 126700978148498335969 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58524143951458724016 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((131006361936 : Int)+1) * 126700978148498335969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68176834197039611952 rfl
  have hBridge5 : (rdn q11EdgeS000G027082E2AtanRatio) = N3.frac (131006361936) 1099511627776 := root129_rdn_cert (131006361936 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131006361936 : Int) * 68719476736 = (8187897621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082E2AtanRatio) = q11EdgeS000G027082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082E2AtanUp_exact : rup q11EdgeS000G027082E2AtanRatio = q11EdgeS000G027082E2AtanUp := by
  have hBridge1 : q11EdgeS000G027082E2AtanRatio = N3.frac (15096369862500000000) (126700978148498335969) := rfl
  have hInt2 : 0 < (126700978148498335969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131006361937 : Int)-1) * 126700978148498335969 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58524143951458724015 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (131006361937 : Int) * 126700978148498335969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68176834197039611953 rfl
  have hBridge5 : (rup q11EdgeS000G027082E2AtanRatio) = N3.frac (131006361937) 1099511627776 := root129_rup_cert (131006361937 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082E2AtanUp = N3.frac (131006361937) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131006361937 : Int) * 1099511627776 = (131006361937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082E2AtanRatio) = q11EdgeS000G027082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082E2AtanH0 : Rat := ((899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G027082E2AtanH1 : Rat := ((189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G027082E2AtanH2 : Rat := ((8027714520914136820330494389239067651861545008981005379112965602597 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G027082E2AtanH3 : Rat := ((242631010402673360880322357660339810735602135 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G027082E2AtanH4 : Rat := ((51342656304498300213887 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G027082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082E2AtanP1 : Rat := ((67041667451977459641 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G027082E2AtanP2 : Rat := ((4494585174741533885799347117531783848881 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G027082E2AtanP3 : Rat := ((301324484619609915260754422746284029551029842719347820511721 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G027082E2AtanP4 : Rat := ((20201295893006384694814581890464661494599144571776333127593176114084690244952161 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G027082E2AtanP5 : Rat := ((1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G027082E2AtanP6 : Rat := ((90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G027082E2AtanH6_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 6 0 = q11EdgeS000G027082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082E2AtanH5_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 5 1 = q11EdgeS000G027082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-67041667451977459641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH6)) = q11EdgeS000G027082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E2AtanDown ^ 2) 5 0 q11EdgeS000G027082E2AtanH6 q11EdgeS000G027082E2AtanH5 q11EdgeS000G027082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc27f9b402af050a : q11EdgeS000G027082E2AtanH4 = N3.frac (51342656304498300213887) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanH4_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 4 2 = q11EdgeS000G027082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH4 = N3.frac (51342656304498300213887) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fc27f9b402af050a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67041667451977459641 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-67041667451977459641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH5) = N3.frac (-67041667451977459641) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-67041667451977459641 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51342656304498300213887 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH5)) = N3.frac (51342656304498300213887) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51342656304498300213887 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51342656304498300213887 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH5)) = q11EdgeS000G027082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E2AtanDown ^ 2) 4 1 q11EdgeS000G027082E2AtanH5 q11EdgeS000G027082E2AtanH4 q11EdgeS000G027082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04d1fb97d37e2d00 : q11EdgeS000G027082E2AtanH3 = N3.frac (242631010402673360880322357660339810735602135) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanH3_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 3 3 = q11EdgeS000G027082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH3 = N3.frac (242631010402673360880322357660339810735602135) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_04d1fb97d37e2d00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E2AtanH4 = N3.frac (51342656304498300213887) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fc27f9b402af050a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67041667451977459641 : Int) * (51342656304498300213887 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-382455254451927668081506191256023690026063 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH4) = N3.frac (-382455254451927668081506191256023690026063) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-382455254451927668081506191256023690026063 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (242631010402673360880322357660339810735602135 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH4)) = N3.frac (242631010402673360880322357660339810735602135) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (242631010402673360880322357660339810735602135 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (242631010402673360880322357660339810735602135 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH4)) = q11EdgeS000G027082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E2AtanDown ^ 2) 3 2 q11EdgeS000G027082E2AtanH4 q11EdgeS000G027082E2AtanH3 q11EdgeS000G027082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b315bdc92e7f748 : q11EdgeS000G027082E2AtanH2 = N3.frac (8027714520914136820330494389239067651861545008981005379112965602597) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanH2_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 2 4 = q11EdgeS000G027082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH2 = N3.frac (8027714520914136820330494389239067651861545008981005379112965602597) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4b315bdc92e7f748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E2AtanH3 = N3.frac (242631010402673360880322357660339810735602135) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_04d1fb97d37e2d00
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-67041667451977459641 : Int) * (242631010402673360880322357660339810735602135 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-16266387512953311081838748480711127338675467372255237493795933535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH3) = N3.frac (-16266387512953311081838748480711127338675467372255237493795933535) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-16266387512953311081838748480711127338675467372255237493795933535 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8027714520914136820330494389239067651861545008981005379112965602597 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH3)) = N3.frac (8027714520914136820330494389239067651861545008981005379112965602597) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8027714520914136820330494389239067651861545008981005379112965602597 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8027714520914136820330494389239067651861545008981005379112965602597 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH3)) = q11EdgeS000G027082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E2AtanDown ^ 2) 2 3 q11EdgeS000G027082E2AtanH3 q11EdgeS000G027082E2AtanH2 q11EdgeS000G027082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a385f4598e1b0516 : q11EdgeS000G027082E2AtanH1 = N3.frac (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanH1_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 1 5 = q11EdgeS000G027082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH1 = N3.frac (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a385f4598e1b0516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E2AtanH2 = N3.frac (8027714520914136820330494389239067651861545008981005379112965602597) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_4b315bdc92e7f748
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67041667451977459641 : Int) * (8027714520914136820330494389239067651861545008981005379112965602597 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-538191367310536112186974759926012053000451274917336669768317536585396724226606812287677 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH2) = N3.frac (-538191367310536112186974759926012053000451274917336669768317536585396724226606812287677) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-538191367310536112186974759926012053000451274917336669768317536585396724226606812287677 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH2)) = N3.frac (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH2)) = q11EdgeS000G027082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E2AtanDown ^ 2) 1 4 q11EdgeS000G027082E2AtanH2 q11EdgeS000G027082E2AtanH1 q11EdgeS000G027082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a75c9f4dfc381180 : q11EdgeS000G027082E2AtanH0 = N3.frac (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanH0_exact : hsum (-q11EdgeS000G027082E2AtanDown ^ 2) 0 6 = q11EdgeS000G027082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge8 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (-67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E2AtanH0 = N3.frac (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a75c9f4dfc381180
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E2AtanH1 = N3.frac (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a385f4598e1b0516
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67041667451977459641 : Int) * (189854871915836248893261241256747987279674264232226861205273678494110216177145529143363529 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-4242729062373089511272747071086791217705178476911306679675620869809963737392504487926583892047007243862944363 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH1) = N3.frac (-4242729062373089511272747071086791217705178476911306679675620869809963737392504487926583892047007243862944363) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-4242729062373089511272747071086791217705178476911306679675620869809963737392504487926583892047007243862944363 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH1)) = N3.frac (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082E2AtanDown ^ 2)) * q11EdgeS000G027082E2AtanH1)) = q11EdgeS000G027082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E2AtanDown ^ 2) 0 5 q11EdgeS000G027082E2AtanH1 q11EdgeS000G027082E2AtanH0 q11EdgeS000G027082E2AtanH1_exact hBridge33
theorem q11EdgeS000G027082E2AtanP0_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_97b2174baf64b177 : q11EdgeS000G027082E2AtanP1 = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanP1_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP1 = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_97b2174baf64b177
  have hBridge2 : q11EdgeS000G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge10 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (67041667451977459641 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E2AtanP0 * (q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67041667451977459641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (67041667451977459641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E2AtanP0 * (q11EdgeS000G027082E2AtanDown ^ 2)) = q11EdgeS000G027082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2AtanDown ^ 2) 0 q11EdgeS000G027082E2AtanP0 q11EdgeS000G027082E2AtanP1 q11EdgeS000G027082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba56520153f3d197 : q11EdgeS000G027082E2AtanP2 = N3.frac (4494585174741533885799347117531783848881) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanP2_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP2 = N3.frac (4494585174741533885799347117531783848881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ba56520153f3d197
  have hBridge2 : q11EdgeS000G027082E2AtanP1 = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_97b2174baf64b177
  have hBridge3 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge10 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67041667451977459641 : Int) * (67041667451977459641 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (4494585174741533885799347117531783848881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E2AtanP1 * (q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (4494585174741533885799347117531783848881) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4494585174741533885799347117531783848881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (4494585174741533885799347117531783848881 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E2AtanP1 * (q11EdgeS000G027082E2AtanDown ^ 2)) = q11EdgeS000G027082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2AtanDown ^ 2) 1 q11EdgeS000G027082E2AtanP1 q11EdgeS000G027082E2AtanP2 q11EdgeS000G027082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6049dbfa34806f8 : q11EdgeS000G027082E2AtanP3 = N3.frac (301324484619609915260754422746284029551029842719347820511721) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanP3_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP3 = N3.frac (301324484619609915260754422746284029551029842719347820511721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c6049dbfa34806f8
  have hBridge2 : q11EdgeS000G027082E2AtanP2 = N3.frac (4494585174741533885799347117531783848881) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ba56520153f3d197
  have hBridge3 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge10 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4494585174741533885799347117531783848881 : Int) * (67041667451977459641 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (301324484619609915260754422746284029551029842719347820511721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E2AtanP2 * (q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (301324484619609915260754422746284029551029842719347820511721) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301324484619609915260754422746284029551029842719347820511721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (301324484619609915260754422746284029551029842719347820511721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E2AtanP2 * (q11EdgeS000G027082E2AtanDown ^ 2)) = q11EdgeS000G027082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2AtanDown ^ 2) 2 q11EdgeS000G027082E2AtanP2 q11EdgeS000G027082E2AtanP3 q11EdgeS000G027082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_298aa6e5a47c33ef : q11EdgeS000G027082E2AtanP4 = N3.frac (20201295893006384694814581890464661494599144571776333127593176114084690244952161) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanP4_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP4 = N3.frac (20201295893006384694814581890464661494599144571776333127593176114084690244952161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_298aa6e5a47c33ef
  have hBridge2 : q11EdgeS000G027082E2AtanP3 = N3.frac (301324484619609915260754422746284029551029842719347820511721) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c6049dbfa34806f8
  have hBridge3 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge10 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301324484619609915260754422746284029551029842719347820511721 : Int) * (67041667451977459641 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (20201295893006384694814581890464661494599144571776333127593176114084690244952161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E2AtanP3 * (q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (20201295893006384694814581890464661494599144571776333127593176114084690244952161) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20201295893006384694814581890464661494599144571776333127593176114084690244952161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (20201295893006384694814581890464661494599144571776333127593176114084690244952161 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E2AtanP3 * (q11EdgeS000G027082E2AtanDown ^ 2)) = q11EdgeS000G027082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2AtanDown ^ 2) 3 q11EdgeS000G027082E2AtanP3 q11EdgeS000G027082E2AtanP4 q11EdgeS000G027082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0eea7b79ebbea537 : q11EdgeS000G027082E2AtanP5 = N3.frac (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanP5_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP5 = N3.frac (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0eea7b79ebbea537
  have hBridge2 : q11EdgeS000G027082E2AtanP4 = N3.frac (20201295893006384694814581890464661494599144571776333127593176114084690244952161) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_298aa6e5a47c33ef
  have hBridge3 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge10 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20201295893006384694814581890464661494599144571776333127593176114084690244952161 : Int) * (67041667451977459641 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E2AtanP4 * (q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E2AtanP4 * (q11EdgeS000G027082E2AtanDown ^ 2)) = q11EdgeS000G027082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2AtanDown ^ 2) 4 q11EdgeS000G027082E2AtanP4 q11EdgeS000G027082E2AtanP5 q11EdgeS000G027082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c4d46c31fd17638 : q11EdgeS000G027082E2AtanP6 = N3.frac (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanP6_exact : (q11EdgeS000G027082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G027082E2AtanP6 = N3.frac (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_4c4d46c31fd17638
  have hBridge2 : q11EdgeS000G027082E2AtanP5 = N3.frac (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0eea7b79ebbea537
  have hBridge3 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8187897621 : Int) * (8187897621 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (67041667451977459641 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E2AtanDown ^ 2) = (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanDown) := pow_two q11EdgeS000G027082E2AtanDown
  have hBridge10 : (q11EdgeS000G027082E2AtanDown ^ 2) = N3.frac (67041667451977459641) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1354328561357932070760848118400640099564419172277798129184332058368535873770949505536238752353234201 : Int) * (67041667451977459641 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E2AtanP5 * (q11EdgeS000G027082E2AtanDown ^ 2)) = N3.frac (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E2AtanP5 * (q11EdgeS000G027082E2AtanDown ^ 2)) = q11EdgeS000G027082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E2AtanDown ^ 2) 5 q11EdgeS000G027082E2AtanP5 q11EdgeS000G027082E2AtanP6 q11EdgeS000G027082E2AtanP5_exact hBridge19
def q11EdgeS000G027082E2AtanSeries : QI := ⟨((452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Rat) / (5005 * 2 ^ 468)), ((452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G027082E2AtanShifted : QI := ⟨((452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Rat) / (5005 * 2 ^ 468)), ((452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G027082E2AtanPositive : QI := ⟨((105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863 : Rat) / (95462799072265625 * 2 ^ 468)), ((105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G027082E2AtanValue : QI := ⟨((798358592951 : Rat) / 549755813888), ((1596717185905 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_60a5f58e9026f2fb : q11EdgeS000G027082E2AtanSeries.lo = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6934ed90bffee543 : q11EdgeS000G027082E2AtanSeries.hi = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanSeries_exact : atser q11EdgeS000G027082E2AtanRatio = q11EdgeS000G027082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082E2AtanRatio q11EdgeS000G027082E2AtanDown q11EdgeS000G027082E2AtanUp q11EdgeS000G027082E2AtanH0 q11EdgeS000G027082E2AtanP6 q11EdgeS000G027082E2AtanSeries
    q11EdgeS000G027082E2AtanDown_exact q11EdgeS000G027082E2AtanUp_exact q11EdgeS000G027082E2AtanH0_exact q11EdgeS000G027082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2AtanDown = N3.frac (8187897621) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G027082E2AtanUp = N3.frac (131006361937) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082E2AtanH0 = N3.frac (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a75c9f4dfc381180
  have hBridge7 : q11EdgeS000G027082E2AtanP6 = N3.frac (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_4c4d46c31fd17638
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (8187897621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8187897621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8187897621 : Int) * (899946165305552703226177282692807964321932602852791843542631403170090510931731746245597530486088943423432021397 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (7368667065933407716835735997884686804881404837020712148950915878096275952812600858494503701590522633451122643651717396537 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanH0) = N3.frac (7368667065933407716835735997884686804881404837020712148950915878096275952812600858494503701590522633451122643651717396537) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8187897621 : Int) * (90796445031273532378377550858923072739200735265707261787794101448324692487713410215545175484515250431127171858298381841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) = N3.frac (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) / (13 : Rat)) = N3.frac (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7368667065933407716835735997884686804881404837020712148950915878096275952812600858494503701590522633451122643651717396537 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanH0) - ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) / (13 : Rat))) = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7368667065933407716835735997884686804881404837020712148950915878096275952812600858494503701590522633451122643651717396537 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (743431996266821826361184020517582733903311653723535291674703530086570404055705203233659439567689941343245394807019469784073500261 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (452368102882947572304599038276868556292142619174166034232929865458082424803971668610138250620004217603513946795421494556179743273123530057420261 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanH0) + ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) / (13 : Rat))) = N3.frac (452368102882947572304599038276868556292142619174166034232929865458082424803971668610138250620004217603513946795421494556179743273123530057420261) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((131006361937 : Int) * 68719476736 - (8187897621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G027082E2AtanUp - q11EdgeS000G027082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((452368102882947572304599038276868556292142619174166034232929865458082424803971668610138250620004217603513946795421494556179743273123530057420261 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanH0) + ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G027082E2AtanUp - q11EdgeS000G027082E2AtanDown)) = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082E2AtanSeries.lo = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_60a5f58e9026f2fb
  have hBridge52 : q11EdgeS000G027082E2AtanSeries.hi = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6934ed90bffee543
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanH0) - ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) / (13 : Rat))) = q11EdgeS000G027082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanH0) + ((q11EdgeS000G027082E2AtanDown * q11EdgeS000G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G027082E2AtanUp - q11EdgeS000G027082E2AtanDown)) = q11EdgeS000G027082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b7866575108e26de : q11EdgeS000G027082E2AtanShifted.lo = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd013a0f00da9ce9 : q11EdgeS000G027082E2AtanShifted.hi = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanShifted_exact : atanS q11EdgeS000G027082E2AtanReduced = q11EdgeS000G027082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082E2AtanReduced q11EdgeS000G027082E2AtanRatio q11EdgeS000G027082E2AtanIndex q11EdgeS000G027082E2AtanSeries q11EdgeS000G027082E2AtanShifted
    q11EdgeS000G027082E2AtanIndex_exact q11EdgeS000G027082E2AtanRatio_exact q11EdgeS000G027082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2AtanSeries.lo = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_60a5f58e9026f2fb
  have hBridge5 : q11EdgeS000G027082E2AtanSeries.hi = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6934ed90bffee543
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082E2AtanSeries.lo) = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082E2AtanSeries.hi) = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082E2AtanShifted.lo = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7866575108e26de
  have hBridge17 : q11EdgeS000G027082E2AtanShifted.hi = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd013a0f00da9ce9
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082E2AtanSeries.lo) = q11EdgeS000G027082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082E2AtanSeries.hi) = q11EdgeS000G027082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8efa4686892ff606 : q11EdgeS000G027082E2AtanPositive.lo = N3.frac (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9cdf37a64ca38d48 : q11EdgeS000G027082E2AtanPositive.hi = N3.frac (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E2AtanPositive_exact : atanP q11EdgeS000G027082E2AtanMagnitude = q11EdgeS000G027082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082E2AtanMagnitude q11EdgeS000G027082E2AtanReduced q11EdgeS000G027082E2AtanShifted q11EdgeS000G027082E2AtanPositive
    q11EdgeS000G027082E2AtanReduced_exact q11EdgeS000G027082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2AtanMagnitude = N3.frac (126700978148498335969) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (126700978148498335969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111604608285998335968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082E2AtanShifted.lo = N3.frac (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7866575108e26de
  have hBridge24 : q11EdgeS000G027082E2AtanShifted.hi = N3.frac (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd013a0f00da9ce9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (452368102886416875259367707869916047040051652658090876123493855947764487379215713521530039680832985579151751442515855308895199492374533972397541 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082E2AtanShifted.hi) = N3.frac (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (452368102882375129667473585470570444596344080469060484259562743283492903085805009399015357613514299835046825540587195602178338281389793462219291 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082E2AtanShifted.lo) = N3.frac (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082E2AtanPositive.lo = N3.frac (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8efa4686892ff606
  have hBridge46 : q11EdgeS000G027082E2AtanPositive.hi = N3.frac (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cdf37a64ca38d48
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082E2AtanShifted.hi) = q11EdgeS000G027082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082E2AtanShifted.lo) = q11EdgeS000G027082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082E2AtanValue_exact : atanI q11EdgeS000G027082E2AtanArgument = q11EdgeS000G027082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082E2AtanArgument q11EdgeS000G027082E2AtanMagnitude q11EdgeS000G027082E2AtanPositive q11EdgeS000G027082E2AtanValue
    q11EdgeS000G027082E2AtanMagnitude_exact q11EdgeS000G027082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2AtanArgument = N3.frac (126700978148498335969) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (126700978148498335969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126700978148498335969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082E2AtanPositive.lo = N3.frac (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8efa4686892ff606
  have hBridge10 : q11EdgeS000G027082E2AtanPositive.hi = N3.frac (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9cdf37a64ca38d48
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1596717185902 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64650147858661718392045003274585918664590083240105183491527407018818842534387798726935054811153554957880608942700085114389384529543379145736424389566621810688 rfl
  have hInt13 : (105657494563728455796918079019932140506915251465013877827953871281209449823857656570241210159426789375954423126507579342933347483125426125481343413700357290863 : Int) * 1099511627776 < ((1596717185902 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8106408443328531351942309895003335224209416964695354342649761919163150205763333398016669365294177954751719470087159296757429093480947919863575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G027082E2AtanPositive.lo) = N3.frac (1596717185902) 1099511627776 := root129_rdn_cert (1596717185902 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1596717185905 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3898584169984042939282118118130925059624538835729098507575308201085369696364269896945700289244005156749977010498690546210050365856056682372273809290969481215 rfl
  have hInt17 : (105657494563805545976570613830848555425292085998944831754714670094952255619210844968537433486533129099996710393895720482981678749727492926725963170597217207441 : Int) * 1099511627776 ≤ (1596717185905 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68857972132006206804705195051458328829174961369071439326601860736896623043786862228006023887203727755882351402288553864936763257168270383227726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G027082E2AtanPositive.hi) = N3.frac (1596717185905) 1099511627776 := root129_rup_cert (1596717185905 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082E2AtanValue.lo = N3.frac (798358592951) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G027082E2AtanValue.hi = N3.frac (1596717185905) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596717185902 : Int) * 549755813888 = (798358592951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082E2AtanPositive.lo) = q11EdgeS000G027082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596717185905 : Int) * 1099511627776 = (1596717185905 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082E2AtanPositive.hi) = q11EdgeS000G027082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082E2 : EV := ⟨⟨((-383908282231 : Rat) / 549755813888), ((-191954141113 : Rat) / 274877906944)⟩, ⟨((-1970701262767 : Rat) / 2199023255552), ((-15396103615 : Rat) / 17179869184)⟩, ⟨((798358592951 : Rat) / 549755813888), ((1596717185905 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082E2AtU_exact : edge q11EdgeS000G027082E2U q11EdgeS000G027082Y = q11EdgeS000G027082E2 := by
  refine q11Edge082_exact q11EdgeS000G027082E2U q11EdgeS000G027082Y q11EdgeS000G027082E2LogArgument q11EdgeS000G027082E2AtanArgument q11EdgeS000G027082E2LogValue q11EdgeS000G027082E2AtanValue q11EdgeS000G027082E2
    q11EdgeS000G027082E2LogArgument_exact q11EdgeS000G027082E2AtanArgument_exact q11EdgeS000G027082E2LogValue_exact q11EdgeS000G027082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E2U = N3.frac (126700978148498335969) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (126700978148498335969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126700978148498335969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082E2LogValue.lo = N3.frac (-1970701262767) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082E2LogValue.hi = N3.frac (-15396103615) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1970701262767 : Int) * (2199023255552 : Int) = (-1970701262767 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) = N3.frac (-1970701262767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-15396103615 : Int) * (17179869184 : Int) = (-15396103615 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) = N3.frac (-15396103615) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082E2AtanValue.lo = N3.frac (798358592951) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G027082E2AtanValue.hi = N3.frac (1596717185905) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1970701262767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4169724518319 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4169724518319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126700978148498335969 : Int) * (-4169724518319 : Int) * (687500578914911345892193730560000 : Int) = (-528308175080793368401511557116111 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) - (1 : Rat))) = N3.frac (-528308175080793368401511557116111) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (798358592951 : Int) * (1074219654554548977956552704 : Int) = (75326978763083633370234375 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.lo) = N3.frac (75326978763083633370234375) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-528308175080793368401511557116111 : Int) * 1074219654554548977956552704 + (75326978763083633370234375 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (-480098908672419843044561557116111 : Int) * 687500578914911345892193730560000 * 1074219654554548977956552704 := rfl
  have hBridge57 : ((q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.lo)) = N3.frac (-480098908672419843044561557116111) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-15396103615 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-32575972799 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) - (1 : Rat)) = N3.frac (-32575972799) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5371098272772744889782763520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126700978148498335969 : Int) * (-32575972799 : Int) * (5371098272772744889782763520000 : Int) = (-4127407617772175175222907307231 : Int) * 312639066994466405000 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4127407617772175175222907307231) (5371098272772744889782763520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1596717185905 : Int) * (2148439309109097955913105408 : Int) = (150653957526450323675390625 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.hi) = N3.frac (150653957526450323675390625) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5371098272772744889782763520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5371098272772744889782763520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4127407617772175175222907307231 : Int) * 2148439309109097955913105408 + (150653957526450323675390625 : Int) * 5371098272772744889782763520000) * (5371098272772744889782763520000 : Int) = (-3750772723956049366034430744731 : Int) * 5371098272772744889782763520000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.hi)) = N3.frac (-3750772723956049366034430744731) (5371098272772744889782763520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-767816564462 : Int) * 687500578914911345892193730560000 ≤ (-480098908672419843044561557116111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189840643440437054146097514020864 rfl
  have hInt80 : (-480098908672419843044561557116111 : Int) * 1099511627776 < ((-767816564462 : Int)+1) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497659935474474291746096216539135 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.lo))) = N3.frac (-767816564462) 1099511627776 := root129_rdn_cert (-767816564462 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5371098272772744889782763520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-767816564452 : Int)-1) * 5371098272772744889782763520000 < (-3750772723956049366034430744731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5073902956883833221815409311743 rfl
  have hInt84 : (-3750772723956049366034430744731 : Int) * 1099511627776 ≤ (-767816564452 : Int) * 5371098272772744889782763520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297195315888911667967354208256 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.hi))) = N3.frac (-767816564452) 1099511627776 := root129_rup_cert (-767816564452 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082E2.g.lo = N3.frac (-383908282231) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-767816564462 : Int) * 549755813888 = (-383908282231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.lo))) = q11EdgeS000G027082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082E2.g.hi = N3.frac (-191954141113) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-767816564452 : Int) * 274877906944 = (-191954141113 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E2AtanValue.hi))) = q11EdgeS000G027082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082E2.l.lo = N3.frac (-1970701262767) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1970701262767 : Int) * 2199023255552 = (-1970701262767 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.lo) = q11EdgeS000G027082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082E2.l.hi = N3.frac (-15396103615) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-15396103615 : Int) * 17179869184 = (-15396103615 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E2LogValue.hi) = q11EdgeS000G027082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082E2.a.lo = N3.frac (798358592951) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (798358592951 : Int) * 549755813888 = (798358592951 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G027082E2AtanValue.lo = q11EdgeS000G027082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082E2.a.hi = N3.frac (1596717185905) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1596717185905 : Int) * 1099511627776 = (1596717185905 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082E2AtanValue.hi = q11EdgeS000G027082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082E2_exact : edge (q11EdgeS000G027082X - 2) q11EdgeS000G027082Y = q11EdgeS000G027082E2 := by
  rw [q11EdgeS000G027082E2U_exact]
  exact q11EdgeS000G027082E2AtU_exact

end Li2Lean.P0.Q11Data
end
