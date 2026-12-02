/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082E2U : Rat := ((2030277961087462588961 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082E2LogArgument : Rat := ((4143027911576872303189190081509760839059521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082E2AtanArgument : Rat := ((2030277961087462588961 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082E2U_exact : q11EdgeS000G016082X - 2 = q11EdgeS000G016082E2U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 1 - (2 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (2030277961087462588961 : Int) * 5000800873831521445000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082X - (2 : Rat)) = N3.frac (2030277961087462588961) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082E2U = N3.frac (2030277961087462588961) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2030277961087462588961 : Int) * 5000800873831521445000 = (2030277961087462588961 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X - (2 : Rat)) = q11EdgeS000G016082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082E2LogArgument_exact : q11EdgeS000G016082E2U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082E2LogArgument := by
  have hBridge1 : q11EdgeS000G016082E2U = N3.frac (2030277961087462588961) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2030277961087462588961 : Int) * (2030277961087462588961 : Int) * (25008009379714108465839870883494888025000000 : Int) = (4122028599277464254566690081509760839059521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082E2U * q11EdgeS000G016082E2U) = N3.frac (4122028599277464254566690081509760839059521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2U ^ 2) = (q11EdgeS000G016082E2U * q11EdgeS000G016082E2U) := pow_two q11EdgeS000G016082E2U
  have hBridge8 : (q11EdgeS000G016082E2U ^ 2) = N3.frac (4122028599277464254566690081509760839059521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4122028599277464254566690081509760839059521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (4143027911576872303189190081509760839059521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082E2U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (4143027911576872303189190081509760839059521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082E2LogArgument = N3.frac (4143027911576872303189190081509760839059521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4143027911576872303189190081509760839059521 : Int) * 25008009379714108465839870883494888025000000 = (4143027911576872303189190081509760839059521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082E2U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082E2AtanArgument_exact : q11EdgeS000G016082E2U / q11EdgeS000G016082Y = q11EdgeS000G016082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G016082E2U = N3.frac (2030277961087462588961) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2030277961087462588961 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (2030277961087462588961 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082E2U / q11EdgeS000G016082Y) = N3.frac (2030277961087462588961) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082E2AtanArgument = N3.frac (2030277961087462588961) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2030277961087462588961 : Int) * 144911394650000000000 = (2030277961087462588961 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082E2U / q11EdgeS000G016082Y) = q11EdgeS000G016082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082E2LogK : Int := -3
def q11EdgeS000G016082E2LogDown : Rat := ((728615747669 : Rat) / 549755813888)
def q11EdgeS000G016082E2LogUp : Rat := ((1457231495339 : Rat) / 1099511627776)
def q11EdgeS000G016082E2LogY : Rat := ((178859933781 : Rat) / 1278371561557)
theorem q11EdgeS000G016082E2LogK_exact : logRed q11EdgeS000G016082E2LogArgument = q11EdgeS000G016082E2LogK := by
  have hBridge1 : q11EdgeS000G016082E2LogArgument = N3.frac (4143027911576872303189190081509760839059521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4622178641511179446374200050737137162877119 : Int) * 4143027911576872303189190081509760839059521 + (765747278534258417963588321709107138673218 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082E2LogArgument.num = (4143027911576872303189190081509760839059521 : Int) ∧ q11EdgeS000G016082E2LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-4622178641511179446374200050737137162877119) (765747278534258417963588321709107138673218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4143027911576872303189190081509760839059521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4143027911576872303189190081509760839059521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4143027911576872303189190081509760839059521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3126001172464263558229983860436861003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4143027911576872303189190081509760839059521 : Int) * 8 * (3126001172464263558229983860436861003125000 : Int) = (4143027911576872303189190081509760839059521 : Int) * 25008009379714108465839870883494888025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G016082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4143027911576872303189190081509760839059521) (3126001172464263558229983860436861003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3126001172464263558229983860436861003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126001172464263558229983860436861003124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4143027911576872303189190081509760839059521 : Int) * 3 ≤ (4 : Int) * 3126001172464263558229983860436861003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74920955126437323352365197218161495321437 rfl
  have hBridge43 : (q11EdgeS000G016082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3126001172464263558229983860436861003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126001172464263558229983860436861003124999 rfl
  have hInt46 : (2 : Int) * 3126001172464263558229983860436861003125000 ≤ (4143027911576872303189190081509760839059521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6177081389802089793107602523655560510928563 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G016082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4143027911576872303189190081509760839059521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G016082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G016082E2LogDown_exact : rdn (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK) = q11EdgeS000G016082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G016082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G016082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G016082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G016082E2LogArgument = N3.frac (4143027911576872303189190081509760839059521) (25008009379714108465839870883494888025000000) := rfl
  have hInt11 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3126001172464263558229983860436861003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4143027911576872303189190081509760839059521 : Int) * 8 * (3126001172464263558229983860436861003125000 : Int) = (4143027911576872303189190081509760839059521 : Int) * 25008009379714108465839870883494888025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK) = N3.frac (4143027911576872303189190081509760839059521) (3126001172464263558229983860436861003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3126001172464263558229983860436861003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1457231495338 : Int) * 3126001172464263558229983860436861003125000 ≤ (4143027911576872303189190081509760839059521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 848645708016565155858402268091054729605296 rfl
  have hInt19 : (4143027911576872303189190081509760839059521 : Int) * 1099511627776 < ((1457231495338 : Int)+1) * 3126001172464263558229983860436861003125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277355464447698402371581592345806273519703 rfl
  have hBridge20 : (rdn (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK)) = N3.frac (1457231495338) 1099511627776 := root129_rdn_cert (1457231495338 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G016082E2LogDown = N3.frac (728615747669) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1457231495338 : Int) * 549755813888 = (728615747669 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK)) = q11EdgeS000G016082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G016082E2LogUp_exact : rup (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK) = q11EdgeS000G016082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G016082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G016082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G016082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G016082E2LogArgument = N3.frac (4143027911576872303189190081509760839059521) (25008009379714108465839870883494888025000000) := rfl
  have hInt18 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3126001172464263558229983860436861003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4143027911576872303189190081509760839059521 : Int) * 8 * (3126001172464263558229983860436861003125000 : Int) = (4143027911576872303189190081509760839059521 : Int) * 25008009379714108465839870883494888025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK) = N3.frac (4143027911576872303189190081509760839059521) (3126001172464263558229983860436861003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3126001172464263558229983860436861003125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1457231495339 : Int)-1) * 3126001172464263558229983860436861003125000 < (4143027911576872303189190081509760839059521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848645708016565155858402268091054729605295 rfl
  have hInt26 : (4143027911576872303189190081509760839059521 : Int) * 1099511627776 ≤ (1457231495339 : Int) * 3126001172464263558229983860436861003125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2277355464447698402371581592345806273519704 rfl
  have hBridge27 : (rup (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK)) = N3.frac (1457231495339) 1099511627776 := root129_rup_cert (1457231495339 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G016082E2LogUp = N3.frac (1457231495339) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1457231495339 : Int) * 1099511627776 = (1457231495339 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G016082E2LogArgument / pow2z q11EdgeS000G016082E2LogK)) = q11EdgeS000G016082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G016082E2LogY_exact : logCoordinate q11EdgeS000G016082E2LogDown = q11EdgeS000G016082E2LogY := by
  have hBridge1 : q11EdgeS000G016082E2LogDown = N3.frac (728615747669) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((728615747669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (178859933781 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082E2LogDown - (1 : Rat)) = N3.frac (178859933781) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((728615747669 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1278371561557 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082E2LogDown + (1 : Rat)) = N3.frac (1278371561557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178859933781 : Int) * 549755813888 * (1278371561557 : Int) = (178859933781 : Int) * 549755813888 * (1278371561557 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082E2LogDown - (1 : Rat)) / (q11EdgeS000G016082E2LogDown + (1 : Rat))) = N3.frac (178859933781) (1278371561557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082E2LogDown = ((q11EdgeS000G016082E2LogDown - (1 : Rat)) / (q11EdgeS000G016082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082E2LogDown = N3.frac (178859933781) (1278371561557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt23 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178859933781 : Int) * 1278371561557 = (178859933781 : Int) * 1278371561557 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082E2LogDown = q11EdgeS000G016082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082E2LogH0 : Rat := ((4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868 : Rat) / 4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865)
def q11EdgeS000G016082E2LogH1 : Rat := ((2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769 : Rat) / 8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155)
def q11EdgeS000G016082E2LogH2 : Rat := ((340844592804051804698675262976006641883935063813025106944338686937309662048 : Rat) / 1680363867832121248620393898037650718000628623798020103741280560821608645865)
def q11EdgeS000G016082E2LogH3 : Rat := ((29832376273362225112453844144000676739473110669575 : Rat) / 205645461137821910198624671278418648155730160118077)
def q11EdgeS000G016082E2LogH4 : Rat := ((18264490226583802387510388 : Rat) / 161789151090370581386160651)
def q11EdgeS000G016082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082E2LogP1 : Rat := ((31990875912143704955961 : Rat) / 1634233849397682640264249)
def q11EdgeS000G016082E2LogP2 : Rat := ((1023416141626176326572196202537231752949433521 : Rat) / 2670720274517167664917203523096346079944547534001)
def q11EdgeS000G016082E2LogP3 : Rat := ((32739978793247894725965283232621078777964232106524695327995202168681 : Rat) / 4364581474888626619793230903993897968832801620254597672055274183952230249)
def q11EdgeS000G016082E2LogP4 : Rat := ((1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441 : Rat) / 7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001)
def q11EdgeS000G016082E2LogP5 : Rat := ((33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801 : Rat) / 11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249)
def q11EdgeS000G016082E2LogP6 : Rat := ((1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761 : Rat) / 19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001)
theorem q11EdgeS000G016082E2LogH6_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 6 0 = q11EdgeS000G016082E2LogH6 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082E2LogH5_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 5 1 = q11EdgeS000G016082E2LogH5 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31990875912143704955961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1634233849397682640264249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH6)) = q11EdgeS000G016082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 5 0 q11EdgeS000G016082E2LogH6 q11EdgeS000G016082E2LogH5 q11EdgeS000G016082E2LogH6_exact hBridge32
theorem q11EdgeS000G016082E2LogH4_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 4 2 = q11EdgeS000G016082E2LogH4 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH4 = N3.frac (18264490226583802387510388) (161789151090370581386160651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17976572343374509042906739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31990875912143704955961 : Int) * (1 : Int) * (17976572343374509042906739 : Int) = (31990875912143704955961 : Int) * 1634233849397682640264249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH5) = N3.frac (31990875912143704955961) (17976572343374509042906739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17976572343374509042906739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161789151090370581386160651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17976572343374509042906739 + (31990875912143704955961 : Int) * 9) * (161789151090370581386160651 : Int) = (18264490226583802387510388 : Int) * 9 * 17976572343374509042906739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH5)) = N3.frac (18264490226583802387510388) (161789151090370581386160651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161789151090370581386160651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161789151090370581386160651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18264490226583802387510388 : Int) * 161789151090370581386160651 = (18264490226583802387510388 : Int) * 161789151090370581386160651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH5)) = q11EdgeS000G016082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 4 1 q11EdgeS000G016082E2LogH5 q11EdgeS000G016082E2LogH4 q11EdgeS000G016082E2LogH5_exact hBridge32
theorem q11EdgeS000G016082E2LogH3_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 3 3 = q11EdgeS000G016082E2LogH3 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH3 = N3.frac (29832376273362225112453844144000676739473110669575) (205645461137821910198624671278418648155730160118077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E2LogH4 = N3.frac (18264490226583802387510388) (161789151090370581386160651) := rfl
  have hInt19 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161789151090370581386160651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29377923019688844314089238754059806879390022874011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31990875912143704955961 : Int) * (18264490226583802387510388 : Int) * (29377923019688844314089238754059806879390022874011 : Int) = (64921893381911542623515055705838551440441113652 : Int) * 1634233849397682640264249 * 161789151090370581386160651 := rfl
  have hBridge23 : ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH4) = N3.frac (64921893381911542623515055705838551440441113652) (29377923019688844314089238754059806879390022874011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29377923019688844314089238754059806879390022874011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205645461137821910198624671278418648155730160118077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29377923019688844314089238754059806879390022874011 + (64921893381911542623515055705838551440441113652 : Int) * 7) * (205645461137821910198624671278418648155730160118077 : Int) = (29832376273362225112453844144000676739473110669575 : Int) * 7 * 29377923019688844314089238754059806879390022874011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH4)) = N3.frac (29832376273362225112453844144000676739473110669575) (205645461137821910198624671278418648155730160118077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205645461137821910198624671278418648155730160118077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205645461137821910198624671278418648155730160118077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29832376273362225112453844144000676739473110669575 : Int) * 205645461137821910198624671278418648155730160118077 = (29832376273362225112453844144000676739473110669575 : Int) * 205645461137821910198624671278418648155730160118077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH4)) = q11EdgeS000G016082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 3 2 q11EdgeS000G016082E2LogH4 q11EdgeS000G016082E2LogH3 q11EdgeS000G016082E2LogH4_exact hBridge32
theorem q11EdgeS000G016082E2LogH2_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 2 4 = q11EdgeS000G016082E2LogH2 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH2 = N3.frac (340844592804051804698675262976006641883935063813025106944338686937309662048) (1680363867832121248620393898037650718000628623798020103741280560821608645865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E2LogH3 = N3.frac (29832376273362225112453844144000676739473110669575) (205645461137821910198624671278418648155730160118077) := rfl
  have hInt19 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205645461137821910198624671278418648155730160118077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (336072773566424249724078779607530143600125724759604020748256112164321729173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31990875912143704955961 : Int) * (29832376273362225112453844144000676739473110669575 : Int) * (336072773566424249724078779607530143600125724759604020748256112164321729173 : Int) = (954363847525510994919296673695299656761867810684217239216514954597586575 : Int) * 1634233849397682640264249 * 205645461137821910198624671278418648155730160118077 := rfl
  have hBridge23 : ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH3) = N3.frac (954363847525510994919296673695299656761867810684217239216514954597586575) (336072773566424249724078779607530143600125724759604020748256112164321729173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336072773566424249724078779607530143600125724759604020748256112164321729173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1680363867832121248620393898037650718000628623798020103741280560821608645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 336072773566424249724078779607530143600125724759604020748256112164321729173 + (954363847525510994919296673695299656761867810684217239216514954597586575 : Int) * 5) * (1680363867832121248620393898037650718000628623798020103741280560821608645865 : Int) = (340844592804051804698675262976006641883935063813025106944338686937309662048 : Int) * 5 * 336072773566424249724078779607530143600125724759604020748256112164321729173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH3)) = N3.frac (340844592804051804698675262976006641883935063813025106944338686937309662048) (1680363867832121248620393898037650718000628623798020103741280560821608645865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1680363867832121248620393898037650718000628623798020103741280560821608645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1680363867832121248620393898037650718000628623798020103741280560821608645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340844592804051804698675262976006641883935063813025106944338686937309662048 : Int) * 1680363867832121248620393898037650718000628623798020103741280560821608645865 = (340844592804051804698675262976006641883935063813025106944338686937309662048 : Int) * 1680363867832121248620393898037650718000628623798020103741280560821608645865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH3)) = q11EdgeS000G016082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 2 3 q11EdgeS000G016082E2LogH3 q11EdgeS000G016082E2LogH2 q11EdgeS000G016082E2LogH3_exact hBridge32
theorem q11EdgeS000G016082E2LogH1_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 1 5 = q11EdgeS000G016082E2LogH1 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH1 = N3.frac (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769) (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E2LogH2 = N3.frac (340844592804051804698675262976006641883935063813025106944338686937309662048) (1680363867832121248620393898037650718000628623798020103741280560821608645865) := rfl
  have hInt19 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1680363867832121248620393898037650718000628623798020103741280560821608645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2746107512116066333531715786548408290833975124383948070069003805939285444505384426635967546661180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31990875912143704955961 : Int) * (340844592804051804698675262976006641883935063813025106944338686937309662048 : Int) * (2746107512116066333531715786548408290833975124383948070069003805939285444505384426635967546661180385 : Int) = (10903917073719570472133430130745982015337795660979862152015502922444112227980818438728427633068128 : Int) * 1634233849397682640264249 * 1680363867832121248620393898037650718000628623798020103741280560821608645865 := rfl
  have hBridge23 : ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH2) = N3.frac (10903917073719570472133430130745982015337795660979862152015502922444112227980818438728427633068128) (2746107512116066333531715786548408290833975124383948070069003805939285444505384426635967546661180385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2746107512116066333531715786548408290833975124383948070069003805939285444505384426635967546661180385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2746107512116066333531715786548408290833975124383948070069003805939285444505384426635967546661180385 + (10903917073719570472133430130745982015337795660979862152015502922444112227980818438728427633068128 : Int) * 3) * (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 : Int) = (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769 : Int) * 3 * 2746107512116066333531715786548408290833975124383948070069003805939285444505384426635967546661180385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH2)) = N3.frac (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769) (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769 : Int) * 8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 = (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769 : Int) * 8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH2)) = q11EdgeS000G016082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 1 4 q11EdgeS000G016082E2LogH2 q11EdgeS000G016082E2LogH1 q11EdgeS000G016082E2LogH2_exact hBridge32
theorem q11EdgeS000G016082E2LogH0_exact : hsum (q11EdgeS000G016082E2LogY ^ 2) 0 6 = q11EdgeS000G016082E2LogH0 := by
  have hBridge1 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt2 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge6 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge8 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082E2LogH0 = N3.frac (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868) (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082E2LogH1 = N3.frac (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769) (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155) := rfl
  have hInt19 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31990875912143704955961 : Int) * (2778819263337225044948116076940646236879988511366887656525050314706617781189326881952152829560384769 : Int) * (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) = (29632287411898582507738419427518891206494714052735141216201842091976841657669582586072755081833374074711633653406453386003 : Int) * 1634233849397682640264249 * 8238322536348199000595147359645224872501925373151844210207011417817856333516153279907902639983541155 := rfl
  have hBridge23 : ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH1) = N3.frac (29632287411898582507738419427518891206494714052735141216201842091976841657669582586072755081833374074711633653406453386003) (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 + (29632287411898582507738419427518891206494714052735141216201842091976841657669582586072755081833374074711633653406453386003 : Int) * 1) * (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) = (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868 : Int) * 1 * 4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH1)) = N3.frac (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868) (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868 : Int) * 4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 = (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868 : Int) * 4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082E2LogY ^ 2) * q11EdgeS000G016082E2LogH1)) = q11EdgeS000G016082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 0 5 q11EdgeS000G016082E2LogH1 q11EdgeS000G016082E2LogH0 q11EdgeS000G016082E2LogH1_exact hBridge32
theorem q11EdgeS000G016082E2LogP0_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082E2LogP0 := by
  have hBridge1 : q11EdgeS000G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082E2LogP1_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082E2LogP1 := by
  have hBridge1 : q11EdgeS000G016082E2LogP1 = N3.frac (31990875912143704955961) (1634233849397682640264249) := rfl
  have hBridge2 : q11EdgeS000G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt4 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge8 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge10 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31990875912143704955961 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1 * 1634233849397682640264249 := rfl
  have hBridge15 : (q11EdgeS000G016082E2LogP0 * (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31990875912143704955961 : Int) * 1634233849397682640264249 = (31990875912143704955961 : Int) * 1634233849397682640264249 := rfl
  have hBridge19 : (q11EdgeS000G016082E2LogP0 * (q11EdgeS000G016082E2LogY ^ 2)) = q11EdgeS000G016082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 0 q11EdgeS000G016082E2LogP0 q11EdgeS000G016082E2LogP1 q11EdgeS000G016082E2LogP0_exact hBridge19
theorem q11EdgeS000G016082E2LogP2_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082E2LogP2 := by
  have hBridge1 : q11EdgeS000G016082E2LogP2 = N3.frac (1023416141626176326572196202537231752949433521) (2670720274517167664917203523096346079944547534001) := rfl
  have hBridge2 : q11EdgeS000G016082E2LogP1 = N3.frac (31990875912143704955961) (1634233849397682640264249) := rfl
  have hBridge3 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt4 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge8 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge10 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge9.trans hBridge8
  have hInt11 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2670720274517167664917203523096346079944547534001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31990875912143704955961 : Int) * (31990875912143704955961 : Int) * (2670720274517167664917203523096346079944547534001 : Int) = (1023416141626176326572196202537231752949433521 : Int) * 1634233849397682640264249 * 1634233849397682640264249 := rfl
  have hBridge15 : (q11EdgeS000G016082E2LogP1 * (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (1023416141626176326572196202537231752949433521) (2670720274517167664917203523096346079944547534001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2670720274517167664917203523096346079944547534001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2670720274517167664917203523096346079944547534001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1023416141626176326572196202537231752949433521 : Int) * 2670720274517167664917203523096346079944547534001 = (1023416141626176326572196202537231752949433521 : Int) * 2670720274517167664917203523096346079944547534001 := rfl
  have hBridge19 : (q11EdgeS000G016082E2LogP1 * (q11EdgeS000G016082E2LogY ^ 2)) = q11EdgeS000G016082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 1 q11EdgeS000G016082E2LogP1 q11EdgeS000G016082E2LogP2 q11EdgeS000G016082E2LogP1_exact hBridge19
theorem q11EdgeS000G016082E2LogP3_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082E2LogP3 := by
  have hBridge1 : q11EdgeS000G016082E2LogP3 = N3.frac (32739978793247894725965283232621078777964232106524695327995202168681) (4364581474888626619793230903993897968832801620254597672055274183952230249) := rfl
  have hBridge2 : q11EdgeS000G016082E2LogP2 = N3.frac (1023416141626176326572196202537231752949433521) (2670720274517167664917203523096346079944547534001) := rfl
  have hBridge3 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt4 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge8 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge10 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge9.trans hBridge8
  have hInt11 : (2670720274517167664917203523096346079944547534001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4364581474888626619793230903993897968832801620254597672055274183952230249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1023416141626176326572196202537231752949433521 : Int) * (31990875912143704955961 : Int) * (4364581474888626619793230903993897968832801620254597672055274183952230249 : Int) = (32739978793247894725965283232621078777964232106524695327995202168681 : Int) * 2670720274517167664917203523096346079944547534001 * 1634233849397682640264249 := rfl
  have hBridge15 : (q11EdgeS000G016082E2LogP2 * (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (32739978793247894725965283232621078777964232106524695327995202168681) (4364581474888626619793230903993897968832801620254597672055274183952230249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4364581474888626619793230903993897968832801620254597672055274183952230249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4364581474888626619793230903993897968832801620254597672055274183952230249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32739978793247894725965283232621078777964232106524695327995202168681 : Int) * 4364581474888626619793230903993897968832801620254597672055274183952230249 = (32739978793247894725965283232621078777964232106524695327995202168681 : Int) * 4364581474888626619793230903993897968832801620254597672055274183952230249 := rfl
  have hBridge19 : (q11EdgeS000G016082E2LogP2 * (q11EdgeS000G016082E2LogY ^ 2)) = q11EdgeS000G016082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 2 q11EdgeS000G016082E2LogP2 q11EdgeS000G016082E2LogP3 q11EdgeS000G016082E2LogP2_exact hBridge19
theorem q11EdgeS000G016082E2LogP4_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082E2LogP4 := by
  have hBridge1 : q11EdgeS000G016082E2LogP4 = N3.frac (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441) (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001) := rfl
  have hBridge2 : q11EdgeS000G016082E2LogP3 = N3.frac (32739978793247894725965283232621078777964232106524695327995202168681) (4364581474888626619793230903993897968832801620254597672055274183952230249) := rfl
  have hBridge3 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt4 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge8 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge10 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge9.trans hBridge8
  have hInt11 : (4364581474888626619793230903993897968832801620254597672055274183952230249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32739978793247894725965283232621078777964232106524695327995202168681 : Int) * (31990875912143704955961 : Int) * (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 : Int) = (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441 : Int) * 4364581474888626619793230903993897968832801620254597672055274183952230249 * 1634233849397682640264249 := rfl
  have hBridge15 : (q11EdgeS000G016082E2LogP3 * (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441) (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441 : Int) * 7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 = (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441 : Int) * 7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 := rfl
  have hBridge19 : (q11EdgeS000G016082E2LogP3 * (q11EdgeS000G016082E2LogY ^ 2)) = q11EdgeS000G016082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 3 q11EdgeS000G016082E2LogP3 q11EdgeS000G016082E2LogP4 q11EdgeS000G016082E2LogP3_exact hBridge19
theorem q11EdgeS000G016082E2LogP5_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082E2LogP5 := by
  have hBridge1 : q11EdgeS000G016082E2LogP5 = N3.frac (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801) (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249) := rfl
  have hBridge2 : q11EdgeS000G016082E2LogP4 = N3.frac (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441) (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001) := rfl
  have hBridge3 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt4 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge8 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge10 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge9.trans hBridge8
  have hInt11 : (7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1047380598941009800844242382950465966891589053138585555473601965912495656690141594798457441 : Int) * (31990875912143704955961 : Int) * (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 : Int) = (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801 : Int) * 7132746784717055411770690354671190365802532790607657324854555340102040115598401108145370251068001 * 1634233849397682640264249 := rfl
  have hBridge15 : (q11EdgeS000G016082E2LogP4 * (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801) (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801 : Int) * 11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 = (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801 : Int) * 11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 := rfl
  have hBridge19 : (q11EdgeS000G016082E2LogP4 * (q11EdgeS000G016082E2LogY ^ 2)) = q11EdgeS000G016082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 4 q11EdgeS000G016082E2LogP4 q11EdgeS000G016082E2LogP5 q11EdgeS000G016082E2LogP4_exact hBridge19
theorem q11EdgeS000G016082E2LogP6_exact : (q11EdgeS000G016082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082E2LogP6 := by
  have hBridge1 : q11EdgeS000G016082E2LogP6 = N3.frac (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761) (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001) := rfl
  have hBridge2 : q11EdgeS000G016082E2LogP5 = N3.frac (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801) (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249) := rfl
  have hBridge3 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hInt4 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge8 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge10 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge9.trans hBridge8
  have hInt11 : (11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33506622773508596929629214529286732421670232164470649733294183009265067096422770604431497216947427825229637755801 : Int) * (31990875912143704955961 : Int) * (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 : Int) = (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761 : Int) * 11656576234767097415206906657995426951290359608489887220698477195187241094980148557833975007905893874614340400677108196249 * 1634233849397682640264249 := rfl
  have hBridge15 : (q11EdgeS000G016082E2LogP5 * (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761) (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761 : Int) * 19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 = (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761 : Int) * 19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 := rfl
  have hBridge19 : (q11EdgeS000G016082E2LogP5 * (q11EdgeS000G016082E2LogY ^ 2)) = q11EdgeS000G016082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2LogY ^ 2) 5 q11EdgeS000G016082E2LogP5 q11EdgeS000G016082E2LogP6 q11EdgeS000G016082E2LogP5_exact hBridge19
def q11EdgeS000G016082E2LogPositive : QI := ⟨((-1976668192947 : Rat) / 1099511627776), ((-988334096455 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082E2LogPositive_exact : logPos q11EdgeS000G016082E2LogArgument q11EdgeS000G016082E2LogK = q11EdgeS000G016082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082E2LogArgument q11EdgeS000G016082E2LogK q11EdgeS000G016082E2LogDown q11EdgeS000G016082E2LogUp q11EdgeS000G016082E2LogY q11EdgeS000G016082E2LogH0 q11EdgeS000G016082E2LogP6 q11EdgeS000G016082E2LogPositive
    q11EdgeS000G016082E2LogDown_exact q11EdgeS000G016082E2LogUp_exact q11EdgeS000G016082E2LogY_exact q11EdgeS000G016082E2LogH0_exact q11EdgeS000G016082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2LogDown = N3.frac (728615747669) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G016082E2LogUp = N3.frac (1457231495339) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082E2LogY = N3.frac (178859933781) (1278371561557) := rfl
  have hBridge7 : q11EdgeS000G016082E2LogH0 = N3.frac (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868) (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865) := rfl
  have hBridge8 : q11EdgeS000G016082E2LogP6 = N3.frac (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761) (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (728615747669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728615747668 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1278371561557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278371561556 rfl
  have hInt15 : (0 : Int) * 1278371561557 ≤ (178859933781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178859933781 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G016082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178859933781 : Int) * (4517414137797231087362397482755758267453283163321341721185115562239064663225026777352153133125602515801232687914093108941868 : Int) * (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) = (807984393547765961490793039715096013113137514102697388275242334304911689755805355299157939908616943531935484718487332482010929458442908 : Int) * 1278371561557 * 4487781850385332504854659063328239376246788449268606579968913720147087821567357194766080378043769141726521054260686655555865 := rfl
  have hBridge21 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0) = N3.frac (807984393547765961490793039715096013113137514102697388275242334304911689755805355299157939908616943531935484718487332482010929458442908) (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (807984393547765961490793039715096013113137514102697388275242334304911689755805355299157939908616943531935484718487332482010929458442908 : Int) * (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) = (1615968787095531922981586079430192026226275028205394776550484668609823379511610710598315879817233887063870969436974664964021858916885816 : Int) * 1 * 5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) = N3.frac (1615968787095531922981586079430192026226275028205394776550484668609823379511610710598315879817233887063870969436974664964021858916885816) (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24352430402731065849225932508340306237021896159391041772315005572163530035254244781458456338602728922271468021916383279690458798380781906182264722346698875557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178859933781 : Int) * (1071906211382321872991061290775666612859589828185209442379090004069617604762818904419676409162085940643500088529016800263921365577279761 : Int) * (24352430402731065849225932508340306237021896159391041772315005572163530035254244781458456338602728922271468021916383279690458798380781906182264722346698875557 : Int) = (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * 1278371561557 * 19049571450940979240895211897757222721861788274961496662363135854543046553484591989580045578318871515593623713075337156618345643989465581110602001 := rfl
  have hBridge31 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) = N3.frac (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341) (24352430402731065849225932508340306237021896159391041772315005572163530035254244781458456338602728922271468021916383279690458798380781906182264722346698875557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1278371561557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178859933781 : Int) * (178859933781 : Int) * (1634233849397682640264249 : Int) = (31990875912143704955961 : Int) * 1278371561557 * 1278371561557 := rfl
  have hBridge36 : (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) = N3.frac (31990875912143704955961) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G016082E2LogY ^ 2) = (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogY) := pow_two q11EdgeS000G016082E2LogY
  have hBridge38 : (q11EdgeS000G016082E2LogY ^ 2) = N3.frac (31990875912143704955961) (1634233849397682640264249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1634233849397682640264249 - (31990875912143704955961 : Int) * 1) * (1634233849397682640264249 : Int) = (1602242973485538935308288 : Int) * 1 * 1634233849397682640264249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2)) = N3.frac (1602242973485538935308288) (1634233849397682640264249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24352430402731065849225932508340306237021896159391041772315005572163530035254244781458456338602728922271468021916383279690458798380781906182264722346698875557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1634233849397682640264249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23875720426701615735614341955577482012286254351674957804892028366252327882825736382211711414472004281328731929224257599435368785655229220586479964255980355584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1602242973485538935308288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * 1634233849397682640264249 * (23875720426701615735614341955577482012286254351674957804892028366252327882825736382211711414472004281328731929224257599435368785655229220586479964255980355584 : Int) = (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * 24352430402731065849225932508340306237021896159391041772315005572163530035254244781458456338602728922271468021916383279690458798380781906182264722346698875557 * (1602242973485538935308288 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))) = N3.frac (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341) (23875720426701615735614341955577482012286254351674957804892028366252327882825736382211711414472004281328731929224257599435368785655229220586479964255980355584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23875720426701615735614341955577482012286254351674957804892028366252327882825736382211711414472004281328731929224257599435368785655229220586479964255980355584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * (11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 : Int) = (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * 1 * 23875720426701615735614341955577482012286254351674957804892028366252327882825736382211711414472004281328731929224257599435368785655229220586479964255980355584 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2)))) = N3.frac (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341) (11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G016082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G016082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G016082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G016082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1457231495339 : Int) * 549755813888 - (728615747669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G016082E2LogUp - q11EdgeS000G016082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1457231495338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (728615747669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1457231495338 : Int) = (1 : Int) * 1099511627776 * (728615747669 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G016082E2LogUp - q11EdgeS000G016082E2LogDown) / q11EdgeS000G016082E2LogDown) = N3.frac (1) (1457231495338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1615968787095531922981586079430192026226275028205394776550484668609823379511610710598315879817233887063870969436974664964021858916885816 : Int) * 11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 - (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * 5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805) * (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) = (1294587317174069820351002200079641337349470937357775095613843053107293726906345544613901075836096891888443359623402909575801582273175391641852975636637397280219 : Int) * 5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 * 11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) = N3.frac (1294587317174069820351002200079641337349470937357775095613843053107293726906345544613901075836096891888443359623402909575801582273175391641852975636637397280219) (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G016082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1294587317174069820351002200079641337349470937357775095613843053107293726906345544613901075836096891888443359623402909575801582273175391641852975636637397280219 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920) * (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 : Int) = (-787990992039988811631967135506680506533610080373208720783219248992774863272769391456264659124908593290761527621629671551087322791991720190259533340225685766080396331524681493 : Int) * 4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogK : Rat) * L2.hi)) = N3.frac (-787990992039988811631967135506680506533610080373208720783219248992774863272769391456264659124908593290761527621629671551087322791991720190259533340225685766080396331524681493) (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1615968787095531922981586079430192026226275028205394776550484668609823379511610710598315879817233887063870969436974664964021858916885816 : Int) * 11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 + (191721073987284678677209114873048116502198799720027728267539973226930825301869619455398290776178553039327522362367582592241478770543350890571506341 : Int) * 5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805) * (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) = (1294587317321695047321211402661092355801717987064468171398264403873299506291082280096340682816753575786100845463685101794824620869201330295171355822377457162789 : Int) * 5737052692004260456399720790113764325068102603697739068172345428941434750183079800330713160215990054602942367176271928018022929899881805 * 11937860213350807867807170977788741006143127175837478902446014183126163941412868191105855707236002140664365964612128799717684392827614610293239982127990177792 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) = N3.frac (1294587317321695047321211402661092355801717987064468171398264403873299506291082280096340682816753575786100845463685101794824620869201330295171355822377457162789) (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1457231495338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1294587317321695047321211402661092355801717987064468171398264403873299506291082280096340682816753575786100845463685101794824620869201330295171355822377457162789 : Int) * 1457231495338 + (1 : Int) * 4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920) * (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) = (1294587317324849025393222546258263918642942933995107405146188146333068048769023855027714027809390839531058859618025055936571169579350485441731111714440234670629 : Int) * 4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 * 1457231495338 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogUp - q11EdgeS000G016082E2LogDown) / q11EdgeS000G016082E2LogDown)) = N3.frac (1294587317324849025393222546258263918642942933995107405146188146333068048769023855027714027809390839531058859618025055936571169579350485441731111714440234670629) (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G016082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1294587317324849025393222546258263918642942933995107405146188146333068048769023855027714027809390839531058859618025055936571169579350485441731111714440234670629 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920) * (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 : Int) = (-787990992025609386100960458382176153546245380140066029610195986481152757674796191917526058267591068342322619680147153466252563080220508321634649540527930690120361753262559467 : Int) * 4596076182140061029105760826448665287365103962697429377441715460503573117443954253575754447285860824155780896375669587891308491238631624962897393119276218449920 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogUp - q11EdgeS000G016082E2LogDown) / q11EdgeS000G016082E2LogDown)) + ((q11EdgeS000G016082E2LogK : Rat) * L2.lo)) = N3.frac (-787990992025609386100960458382176153546245380140066029610195986481152757674796191917526058267591068342322619680147153466252563080220508321634649540527930690120361753262559467) (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1976668192947 : Int) * 438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 ≤ (-787990992039988811631967135506680506533610080373208720783219248992774863272769391456264659124908593290761527621629671551087322791991720190259533340225685766080396331524681493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351188164969078690299679708270834441834891332705337885198163199778294685132128026907677190593795090176125493425032960005904237446232656857867851302680486242078507711628050432 rfl
  have hInt114 : (-787990992039988811631967135506680506533610080373208720783219248992774863272769391456264659124908593290761527621629671551087322791991720190259533340225685766080396331524681493 : Int) * 1099511627776 < ((-1976668192947 : Int)+1) * 438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87127816146268316412829525818889649443671590983305510935423250846512016284264705099898268627650072039658664935988996236781890334551151369947528137558105757921492288371949567 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogK : Rat) * L2.hi))) = N3.frac (-1976668192947) 1099511627776 := root129_rdn_cert (-1976668192947 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1976668192910 : Int)-1) * 438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 < (-787990992025609386100960458382176153546245380140066029610195986481152757674796191917526058267591068342322619680147153466252563080220508321634649540527930690120361753262559467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382158416897511173737991451375817069711633155642249847656830421497327905403321073028901635571323391239152606532267245944593387105932210001044811835875319308309961722831044607 rfl
  have hInt118 : (-787990992025609386100960458382176153546245380140066029610195986481152757674796191917526058267591068342322619680147153466252563080220508321634649540527930690120361753262559467 : Int) * 1099511627776 ≤ (-1976668192910 : Int) * 438315981115347006712509234089724091278562923688643396133586450624806701416392732007575459221445162215784158361021956242686127780783808227815379440238592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56157564217835832974517782713907021566929768046393548476756029127478796013071658978673823650121770976631551828754710298092740674851598226770567604363272691690038277168955392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogUp - q11EdgeS000G016082E2LogDown) / q11EdgeS000G016082E2LogDown)) + ((q11EdgeS000G016082E2LogK : Rat) * L2.lo))) = N3.frac (-1976668192910) 1099511627776 := root129_rup_cert (-1976668192910 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G016082E2LogPositive.lo = N3.frac (-1976668192947) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G016082E2LogPositive.hi = N3.frac (-988334096455) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1976668192947 : Int) * 1099511627776 = (-1976668192947 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogK : Rat) * L2.hi))) = q11EdgeS000G016082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1976668192910 : Int) * 549755813888 = (-988334096455 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082E2LogY * q11EdgeS000G016082E2LogP6) / ((1 : Rat) - (q11EdgeS000G016082E2LogY ^ 2))))) + ((q11EdgeS000G016082E2LogUp - q11EdgeS000G016082E2LogDown) / q11EdgeS000G016082E2LogDown)) + ((q11EdgeS000G016082E2LogK : Rat) * L2.lo))) = q11EdgeS000G016082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G016082E2LogValue : QI := ⟨((-1976668192947 : Rat) / 1099511627776), ((-988334096455 : Rat) / 549755813888)⟩
theorem q11EdgeS000G016082E2LogValue_exact : logI q11EdgeS000G016082E2LogArgument = q11EdgeS000G016082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082E2LogArgument q11EdgeS000G016082E2LogK q11EdgeS000G016082E2LogPositive q11EdgeS000G016082E2LogValue q11EdgeS000G016082E2LogK_exact q11EdgeS000G016082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2LogArgument = N3.frac (4143027911576872303189190081509760839059521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (4143027911576872303189190081509760839059521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4143027911576872303189190081509760839059520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082E2LogPositive.lo = N3.frac (-1976668192947) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082E2LogPositive.hi = N3.frac (-988334096455) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G016082E2LogValue.lo = N3.frac (-1976668192947) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082E2LogValue.hi = N3.frac (-988334096455) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1976668192947 : Int) * 1099511627776 = (-1976668192947 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082E2LogPositive.lo = q11EdgeS000G016082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-988334096455 : Int) * 549755813888 = (-988334096455 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G016082E2LogPositive.hi = q11EdgeS000G016082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082E2AtanMagnitude : Rat := ((2030277961087462588961 : Rat) / 144911394650000000000)
def q11EdgeS000G016082E2AtanReduced : Rat := ((144911394650000000000 : Rat) / 2030277961087462588961)
def q11EdgeS000G016082E2AtanRatio : Rat := ((144911394650000000000 : Rat) / 2030277961087462588961)
def q11EdgeS000G016082E2AtanDown : Rat := ((78477807703 : Rat) / 1099511627776)
def q11EdgeS000G016082E2AtanUp : Rat := ((9809725963 : Rat) / 137438953472)
def q11EdgeS000G016082E2AtanIndex : Nat := 0
theorem q11EdgeS000G016082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082E2AtanArgument = q11EdgeS000G016082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082E2AtanArgument = N3.frac (2030277961087462588961) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (2030277961087462588961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030277961087462588961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082E2AtanMagnitude = N3.frac (2030277961087462588961) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2030277961087462588961 : Int) * 144911394650000000000 = (2030277961087462588961 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082E2AtanArgument = q11EdgeS000G016082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082E2AtanMagnitude = q11EdgeS000G016082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G016082E2AtanMagnitude = N3.frac (2030277961087462588961) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (2030277961087462588961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1885366566437462588960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (2030277961087462588961 : Int) = (144911394650000000000 : Int) * 1 * (2030277961087462588961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082E2AtanMagnitude) = N3.frac (144911394650000000000) (2030277961087462588961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082E2AtanReduced = N3.frac (144911394650000000000) (2030277961087462588961) := rfl
  have hInt14 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 2030277961087462588961 = (144911394650000000000 : Int) * 2030277961087462588961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082E2AtanMagnitude) = q11EdgeS000G016082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082E2AtanIndex_exact : atIdx q11EdgeS000G016082E2AtanReduced = q11EdgeS000G016082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G016082E2AtanReduced = N3.frac (144911394650000000000) (2030277961087462588961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2030277961087462588961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2030277961087462588960 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 2030277961087462588961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870986803887462588960 rfl
  have hBridge13 : q11EdgeS000G016082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082E2AtanIndex]
theorem q11EdgeS000G016082E2AtanRatio_exact : (q11EdgeS000G016082E2AtanReduced - (q11EdgeS000G016082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082E2AtanReduced * ((q11EdgeS000G016082E2AtanIndex : Rat) / 4)) = q11EdgeS000G016082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G016082E2AtanReduced = N3.frac (144911394650000000000) (2030277961087462588961) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 2030277961087462588961) * (2030277961087462588961 : Int) = (144911394650000000000 : Int) * 2030277961087462588961 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082E2AtanReduced - ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (2030277961087462588961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2030277961087462588961 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082E2AtanReduced * ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082E2AtanReduced * ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (2030277961087462588961 : Int) = (144911394650000000000 : Int) * 2030277961087462588961 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082E2AtanReduced - ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082E2AtanReduced * ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (2030277961087462588961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082E2AtanRatio = N3.frac (144911394650000000000) (2030277961087462588961) := rfl
  have hInt35 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2030277961087462588961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 2030277961087462588961 = (144911394650000000000 : Int) * 2030277961087462588961 := rfl
  have hBridge38 : ((q11EdgeS000G016082E2AtanReduced - ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082E2AtanReduced * ((q11EdgeS000G016082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082E2AtanDown_exact : rdn q11EdgeS000G016082E2AtanRatio = q11EdgeS000G016082E2AtanDown := by
  have hBridge1 : q11EdgeS000G016082E2AtanRatio = N3.frac (144911394650000000000) (2030277961087462588961) := rfl
  have hInt2 : 0 < (2030277961087462588961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78477807703 : Int) * 2030277961087462588961 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051031977712111433417 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((78477807703 : Int)+1) * 2030277961087462588961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979245983375351155543 rfl
  have hBridge5 : (rdn q11EdgeS000G016082E2AtanRatio) = N3.frac (78477807703) 1099511627776 := root129_rdn_cert (78477807703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78477807703 : Int) * 1099511627776 = (78477807703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082E2AtanRatio) = q11EdgeS000G016082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082E2AtanUp_exact : rup q11EdgeS000G016082E2AtanRatio = q11EdgeS000G016082E2AtanUp := by
  have hBridge1 : q11EdgeS000G016082E2AtanRatio = N3.frac (144911394650000000000) (2030277961087462588961) := rfl
  have hInt2 : 0 < (2030277961087462588961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78477807704 : Int)-1) * 2030277961087462588961 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051031977712111433416 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (78477807704 : Int) * 2030277961087462588961 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979245983375351155544 rfl
  have hBridge5 : (rup q11EdgeS000G016082E2AtanRatio) = N3.frac (78477807704) 1099511627776 := root129_rup_cert (78477807704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082E2AtanUp = N3.frac (9809725963) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78477807704 : Int) * 137438953472 = (9809725963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082E2AtanRatio) = q11EdgeS000G016082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082E2AtanH0 : Rat := ((8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082E2AtanH1 : Rat := ((2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082E2AtanH2 : Rat := ((1219987078215582131206990487998634973679276049391310176048898088386802658613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082E2AtanH3 : Rat := ((144117748857961880642365554263731518386024504368159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082E2AtanH4 : Rat := ((13242755119044099506542055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082E2AtanP1 : Rat := ((6158766301869046136209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082E2AtanP2 : Rat := ((37930402361037726717151731372677791780891681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082E2AtanP3 : Rat := ((233604483877493256311954009329074018110270783451128113489800977329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082E2AtanP4 : Rat := ((1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082E2AtanP5 : Rat := ((8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082E2AtanP6 : Rat := ((54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082E2AtanH6_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 6 0 = q11EdgeS000G016082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082E2AtanH5_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 5 1 = q11EdgeS000G016082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6158766301869046136209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH6)) = q11EdgeS000G016082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E2AtanDown ^ 2) 5 0 q11EdgeS000G016082E2AtanH6 q11EdgeS000G016082E2AtanH5 q11EdgeS000G016082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7bc048890bd5cdca : q11EdgeS000G016082E2AtanH4 = N3.frac (13242755119044099506542055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanH4_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 4 2 = q11EdgeS000G016082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH4 = N3.frac (13242755119044099506542055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bc048890bd5cdca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6158766301869046136209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6158766301869046136209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH5) = N3.frac (-6158766301869046136209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6158766301869046136209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242755119044099506542055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH5)) = N3.frac (13242755119044099506542055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242755119044099506542055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242755119044099506542055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH5)) = q11EdgeS000G016082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E2AtanDown ^ 2) 4 1 q11EdgeS000G016082E2AtanH5 q11EdgeS000G016082E2AtanH4 q11EdgeS000G016082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a2a6f7ab9b96cd56 : q11EdgeS000G016082E2AtanH3 = N3.frac (144117748857961880642365554263731518386024504368159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanH3_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 3 3 = q11EdgeS000G016082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH3 = N3.frac (144117748857961880642365554263731518386024504368159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2a6f7ab9b96cd56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E2AtanH4 = N3.frac (13242755119044099506542055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bc048890bd5cdca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6158766301869046136209 : Int) * (13242755119044099506542055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-81559033971072608542749167882928651416116769495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH4) = N3.frac (-81559033971072608542749167882928651416116769495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-81559033971072608542749167882928651416116769495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144117748857961880642365554263731518386024504368159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH4)) = N3.frac (144117748857961880642365554263731518386024504368159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144117748857961880642365554263731518386024504368159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144117748857961880642365554263731518386024504368159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH4)) = q11EdgeS000G016082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E2AtanDown ^ 2) 3 2 q11EdgeS000G016082E2AtanH4 q11EdgeS000G016082E2AtanH3 q11EdgeS000G016082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93db8c5b59910fad : q11EdgeS000G016082E2AtanH2 = N3.frac (1219987078215582131206990487998634973679276049391310176048898088386802658613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanH2_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 2 4 = q11EdgeS000G016082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH2 = N3.frac (1219987078215582131206990487998634973679276049391310176048898088386802658613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_93db8c5b59910fad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E2AtanH3 = N3.frac (144117748857961880642365554263731518386024504368159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2a6f7ab9b96cd56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6158766301869046136209 : Int) * (144117748857961880642365554263731518386024504368159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-887587535167641838846936003241511557834058228698752385875001821796569231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH3) = N3.frac (-887587535167641838846936003241511557834058228698752385875001821796569231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-887587535167641838846936003241511557834058228698752385875001821796569231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219987078215582131206990487998634973679276049391310176048898088386802658613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH3)) = N3.frac (1219987078215582131206990487998634973679276049391310176048898088386802658613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219987078215582131206990487998634973679276049391310176048898088386802658613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219987078215582131206990487998634973679276049391310176048898088386802658613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH3)) = q11EdgeS000G016082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E2AtanDown ^ 2) 2 3 q11EdgeS000G016082E2AtanH3 q11EdgeS000G016082E2AtanH2 q11EdgeS000G016082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39c4480c7fbfcf7f : q11EdgeS000G016082E2AtanH1 = N3.frac (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanH1_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 1 5 = q11EdgeS000G016082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH1 = N3.frac (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39c4480c7fbfcf7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E2AtanH2 = N3.frac (1219987078215582131206990487998634973679276049391310176048898088386802658613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_93db8c5b59910fad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6158766301869046136209 : Int) * (1219987078215582131206990487998634973679276049391310176048898088386802658613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7513615306029803499323532198576674775102176424209763937988162829735518124567508824847996525018117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH2) = N3.frac (-7513615306029803499323532198576674775102176424209763937988162829735518124567508824847996525018117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7513615306029803499323532198576674775102176424209763937988162829735518124567508824847996525018117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH2)) = N3.frac (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH2)) = q11EdgeS000G016082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E2AtanDown ^ 2) 1 4 q11EdgeS000G016082E2AtanH2 q11EdgeS000G016082E2AtanH1 q11EdgeS000G016082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a8672d915fd6796 : q11EdgeS000G016082E2AtanH0 = N3.frac (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanH0_exact : hsum (-q11EdgeS000G016082E2AtanDown ^ 2) 0 6 = q11EdgeS000G016082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge8 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (-6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082E2AtanH0 = N3.frac (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a8672d915fd6796
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082E2AtanH1 = N3.frac (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39c4480c7fbfcf7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6158766301869046136209 : Int) * (2459551411182621341666926538427256017591021546897724185350844894204928265152072326451673213886727163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15147802348905986526597324843372312068663496708900116617632194890081746301923423968341657809862080796157095547393718145067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH1) = N3.frac (-15147802348905986526597324843372312068663496708900116617632194890081746301923423968341657809862080796157095547393718145067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15147802348905986526597324843372312068663496708900116617632194890081746301923423968341657809862080796157095547393718145067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH1)) = N3.frac (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082E2AtanDown ^ 2)) * q11EdgeS000G016082E2AtanH1)) = q11EdgeS000G016082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082E2AtanDown ^ 2) 0 5 q11EdgeS000G016082E2AtanH1 q11EdgeS000G016082E2AtanH0 q11EdgeS000G016082E2AtanH1_exact hBridge33
theorem q11EdgeS000G016082E2AtanP0_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9beda43c83b7fd9b : q11EdgeS000G016082E2AtanP1 = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanP1_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP1 = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9beda43c83b7fd9b
  have hBridge2 : q11EdgeS000G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge10 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6158766301869046136209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E2AtanP0 * (q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6158766301869046136209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6158766301869046136209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E2AtanP0 * (q11EdgeS000G016082E2AtanDown ^ 2)) = q11EdgeS000G016082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2AtanDown ^ 2) 0 q11EdgeS000G016082E2AtanP0 q11EdgeS000G016082E2AtanP1 q11EdgeS000G016082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0846e29b16d8fba : q11EdgeS000G016082E2AtanP2 = N3.frac (37930402361037726717151731372677791780891681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanP2_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP2 = N3.frac (37930402361037726717151731372677791780891681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0846e29b16d8fba
  have hBridge2 : q11EdgeS000G016082E2AtanP1 = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9beda43c83b7fd9b
  have hBridge3 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge10 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6158766301869046136209 : Int) * (6158766301869046136209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37930402361037726717151731372677791780891681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E2AtanP1 * (q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (37930402361037726717151731372677791780891681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37930402361037726717151731372677791780891681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37930402361037726717151731372677791780891681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E2AtanP1 * (q11EdgeS000G016082E2AtanDown ^ 2)) = q11EdgeS000G016082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2AtanDown ^ 2) 1 q11EdgeS000G016082E2AtanP1 q11EdgeS000G016082E2AtanP2 q11EdgeS000G016082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a814b32807a796c : q11EdgeS000G016082E2AtanP3 = N3.frac (233604483877493256311954009329074018110270783451128113489800977329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanP3_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP3 = N3.frac (233604483877493256311954009329074018110270783451128113489800977329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a814b32807a796c
  have hBridge2 : q11EdgeS000G016082E2AtanP2 = N3.frac (37930402361037726717151731372677791780891681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0846e29b16d8fba
  have hBridge3 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge10 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37930402361037726717151731372677791780891681 : Int) * (6158766301869046136209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (233604483877493256311954009329074018110270783451128113489800977329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E2AtanP2 * (q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (233604483877493256311954009329074018110270783451128113489800977329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233604483877493256311954009329074018110270783451128113489800977329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (233604483877493256311954009329074018110270783451128113489800977329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E2AtanP2 * (q11EdgeS000G016082E2AtanDown ^ 2)) = q11EdgeS000G016082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2AtanDown ^ 2) 2 q11EdgeS000G016082E2AtanP2 q11EdgeS000G016082E2AtanP3 q11EdgeS000G016082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e094aa0716812c5c : q11EdgeS000G016082E2AtanP4 = N3.frac (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanP4_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP4 = N3.frac (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e094aa0716812c5c
  have hBridge2 : q11EdgeS000G016082E2AtanP3 = N3.frac (233604483877493256311954009329074018110270783451128113489800977329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a814b32807a796c
  have hBridge3 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge10 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233604483877493256311954009329074018110270783451128113489800977329 : Int) * (6158766301869046136209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E2AtanP3 * (q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E2AtanP3 * (q11EdgeS000G016082E2AtanDown ^ 2)) = q11EdgeS000G016082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2AtanDown ^ 2) 3 q11EdgeS000G016082E2AtanP3 q11EdgeS000G016082E2AtanP4 q11EdgeS000G016082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1e86d68ed5aafff : q11EdgeS000G016082E2AtanP5 = N3.frac (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanP5_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP5 = N3.frac (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1e86d68ed5aafff
  have hBridge2 : q11EdgeS000G016082E2AtanP4 = N3.frac (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e094aa0716812c5c
  have hBridge3 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge10 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1438715423270216353443651045012098015258537518950177621851631991981276980505159455005761 : Int) * (6158766301869046136209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E2AtanP4 * (q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E2AtanP4 * (q11EdgeS000G016082E2AtanDown ^ 2)) = q11EdgeS000G016082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2AtanDown ^ 2) 4 q11EdgeS000G016082E2AtanP4 q11EdgeS000G016082E2AtanP5 q11EdgeS000G016082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64d72500f8cf3581 : q11EdgeS000G016082E2AtanP6 = N3.frac (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanP6_exact : (q11EdgeS000G016082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G016082E2AtanP6 = N3.frac (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64d72500f8cf3581
  have hBridge2 : q11EdgeS000G016082E2AtanP5 = N3.frac (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1e86d68ed5aafff
  have hBridge3 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78477807703 : Int) * (78477807703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158766301869046136209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082E2AtanDown ^ 2) = (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanDown) := pow_two q11EdgeS000G016082E2AtanDown
  have hBridge10 : (q11EdgeS000G016082E2AtanDown ^ 2) = N3.frac (6158766301869046136209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8860712066815869774265140887731633845953113596075732392467865314312207961374512838698849649022261780885700049 : Int) * (6158766301869046136209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082E2AtanP5 * (q11EdgeS000G016082E2AtanDown ^ 2)) = N3.frac (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082E2AtanP5 * (q11EdgeS000G016082E2AtanDown ^ 2)) = q11EdgeS000G016082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082E2AtanDown ^ 2) 5 q11EdgeS000G016082E2AtanP5 q11EdgeS000G016082E2AtanP6 q11EdgeS000G016082E2AtanP5_exact hBridge19
def q11EdgeS000G016082E2AtanSeries : QI := ⟨((11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Rat) / (45045 * 2 ^ 520)), ((11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082E2AtanShifted : QI := ⟨((11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Rat) / (45045 * 2 ^ 520)), ((11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082E2AtanPositive : QI := ⟨((4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082E2AtanValue : QI := ⟨((1648763878701 : Rat) / 1099511627776), ((1648763878703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e2559c9bcfebcc6 : q11EdgeS000G016082E2AtanSeries.lo = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24fd9c4eef02151b : q11EdgeS000G016082E2AtanSeries.hi = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanSeries_exact : atser q11EdgeS000G016082E2AtanRatio = q11EdgeS000G016082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082E2AtanRatio q11EdgeS000G016082E2AtanDown q11EdgeS000G016082E2AtanUp q11EdgeS000G016082E2AtanH0 q11EdgeS000G016082E2AtanP6 q11EdgeS000G016082E2AtanSeries
    q11EdgeS000G016082E2AtanDown_exact q11EdgeS000G016082E2AtanUp_exact q11EdgeS000G016082E2AtanH0_exact q11EdgeS000G016082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2AtanDown = N3.frac (78477807703) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082E2AtanUp = N3.frac (9809725963) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G016082E2AtanH0 = N3.frac (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a8672d915fd6796
  have hBridge7 : q11EdgeS000G016082E2AtanP6 = N3.frac (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_64d72500f8cf3581
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78477807703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78477807703 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (78477807703 : Int) * (8932348025222232276631162606147063832483767075444359355340602475523262263986431315423379491305815505129247395338176346402773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (700991090659662138445860279662533601183727277415765126764448847142280340256363578973013313749091749577128887252463021967699935279960419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanH0) = N3.frac (700991090659662138445860279662533601183727277415765126764448847142280340256363578973013313749091749577128887252463021967699935279960419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78477807703 : Int) * (54571054887670006723475421011147640572927261885864430584268075863816861311014492988422533001144883193334907749880097746443571974241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) = N3.frac (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) / (13 : Rat)) = N3.frac (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((700991090659662138445860279662533601183727277415765126764448847142280340256363578973013313749091749577128887252463021967699935279960419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanH0) - ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) / (13 : Rat))) = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((700991090659662138445860279662533601183727277415765126764448847142280340256363578973013313749091749577128887252463021967699935279960419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4282616751624425053365621185959810356224346406085189917319781994642435257574815856591465350176019622088933461672334732252242293534925267378423 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11016800974637718233929328129617071248354114752554304701784773727047915362731115477911354919156945964506091944738637783915848554744603831499097199042079519256367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanH0) + ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) / (13 : Rat))) = N3.frac (11016800974637718233929328129617071248354114752554304701784773727047915362731115477911354919156945964506091944738637783915848554744603831499097199042079519256367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9809725963 : Int) * 1099511627776 - (78477807703 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082E2AtanUp - q11EdgeS000G016082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11016800974637718233929328129617071248354114752554304701784773727047915362731115477911354919156945964506091944738637783915848554744603831499097199042079519256367 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanH0) + ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G016082E2AtanUp - q11EdgeS000G016082E2AtanDown)) = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082E2AtanSeries.lo = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e2559c9bcfebcc6
  have hBridge52 : q11EdgeS000G016082E2AtanSeries.hi = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24fd9c4eef02151b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanH0) - ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) / (13 : Rat))) = q11EdgeS000G016082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanH0) + ((q11EdgeS000G016082E2AtanDown * q11EdgeS000G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G016082E2AtanUp - q11EdgeS000G016082E2AtanDown)) = q11EdgeS000G016082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_75fc08a39c153e7b : q11EdgeS000G016082E2AtanShifted.lo = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2ac89eaea1b2c48 : q11EdgeS000G016082E2AtanShifted.hi = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanShifted_exact : atanS q11EdgeS000G016082E2AtanReduced = q11EdgeS000G016082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082E2AtanReduced q11EdgeS000G016082E2AtanRatio q11EdgeS000G016082E2AtanIndex q11EdgeS000G016082E2AtanSeries q11EdgeS000G016082E2AtanShifted
    q11EdgeS000G016082E2AtanIndex_exact q11EdgeS000G016082E2AtanRatio_exact q11EdgeS000G016082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2AtanSeries.lo = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e2559c9bcfebcc6
  have hBridge5 : q11EdgeS000G016082E2AtanSeries.hi = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24fd9c4eef02151b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082E2AtanSeries.lo) = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082E2AtanSeries.hi) = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082E2AtanShifted.lo = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75fc08a39c153e7b
  have hBridge17 : q11EdgeS000G016082E2AtanShifted.hi = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2ac89eaea1b2c48
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082E2AtanSeries.lo) = q11EdgeS000G016082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082E2AtanSeries.hi) = q11EdgeS000G016082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_216b72e070dddbc4 : q11EdgeS000G016082E2AtanPositive.lo = N3.frac (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3c4ccd141ba2bf : q11EdgeS000G016082E2AtanPositive.hi = N3.frac (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082E2AtanPositive_exact : atanP q11EdgeS000G016082E2AtanMagnitude = q11EdgeS000G016082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082E2AtanMagnitude q11EdgeS000G016082E2AtanReduced q11EdgeS000G016082E2AtanShifted q11EdgeS000G016082E2AtanPositive
    q11EdgeS000G016082E2AtanReduced_exact q11EdgeS000G016082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2AtanMagnitude = N3.frac (2030277961087462588961) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (2030277961087462588961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1885366566437462588960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082E2AtanShifted.lo = N3.frac (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75fc08a39c153e7b
  have hBridge24 : q11EdgeS000G016082E2AtanShifted.hi = N3.frac (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2ac89eaea1b2c48
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11016800974778337397378311999679655295570147928796750305121117352538366087977440347886491261515265152918586940579532188028212316072929285563570739853701360234287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082E2AtanShifted.hi) = N3.frac (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11016800974637688555395239372351451424599296051068536067064179556681788336641892605835019925683059785651215224922656707606959165464909323460003002009976586784977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082E2AtanShifted.lo) = N3.frac (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082E2AtanPositive.lo = N3.frac (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216b72e070dddbc4
  have hBridge46 : q11EdgeS000G016082E2AtanPositive.hi = N3.frac (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de3c4ccd141ba2bf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082E2AtanShifted.hi) = q11EdgeS000G016082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082E2AtanShifted.lo) = q11EdgeS000G016082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082E2AtanValue_exact : atanI q11EdgeS000G016082E2AtanArgument = q11EdgeS000G016082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082E2AtanArgument q11EdgeS000G016082E2AtanMagnitude q11EdgeS000G016082E2AtanPositive q11EdgeS000G016082E2AtanValue
    q11EdgeS000G016082E2AtanMagnitude_exact q11EdgeS000G016082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2AtanArgument = N3.frac (2030277961087462588961) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (2030277961087462588961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030277961087462588961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082E2AtanPositive.lo = N3.frac (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216b72e070dddbc4
  have hBridge10 : q11EdgeS000G016082E2AtanPositive.hi = N3.frac (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de3c4ccd141ba2bf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648763878701 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148238226857377753891491106172620764800680995569351804180018169612464972620376281629674783017347991548004256270027621509851355872243986091013092111159015360112748749737951232 rfl
  have hInt13 : (4422145792919990594693280096428799156726116590389596708650899411338659209493376481112875454724088776432158459747232739929481368679544661162804063953567124871591595305071780557 : Int) * 1099511627776 < ((1648763878701 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2800759371796256456803391491699363311431291823710845264665479023905341964560595024864663243159059063629229557460491246462352470549944164510730578394109823039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082E2AtanPositive.lo) = N3.frac (1648763878701) 1099511627776 := root129_rdn_cert (1648763878701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648763878703 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148860647040876558678445037539332825680711860607827395409445198825007000290695029674921950077667235147228810528882620135706222770262028591279640852874913465878453218101428223 rfl
  have hInt17 : (4422145792922673258472655833692090747559766248239190207486209242549634202851053592897791442074029532456271608688098514684837850831998905780824562948725184258811090940312968499 : Int) * 1099511627776 ≤ (1648763878703 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2800136951612757652016437560332651250551260958672369673436051994692799936890276276819416076098739820030005003201636247836497603651926122010464029652393924934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082E2AtanPositive.hi) = N3.frac (1648763878703) 1099511627776 := root129_rup_cert (1648763878703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082E2AtanValue.lo = N3.frac (1648763878701) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082E2AtanValue.hi = N3.frac (1648763878703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648763878701 : Int) * 1099511627776 = (1648763878701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082E2AtanPositive.lo) = q11EdgeS000G016082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648763878703 : Int) * 1099511627776 = (1648763878703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082E2AtanPositive.hi) = q11EdgeS000G016082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082E2 : EV := ⟨⟨((-799868378667 : Rat) / 1099511627776), ((-399934189329 : Rat) / 549755813888)⟩, ⟨((-1976668192947 : Rat) / 2199023255552), ((-988334096455 : Rat) / 1099511627776)⟩, ⟨((1648763878701 : Rat) / 1099511627776), ((1648763878703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082E2AtU_exact : edge q11EdgeS000G016082E2U q11EdgeS000G016082Y = q11EdgeS000G016082E2 := by
  refine q11Edge082_exact q11EdgeS000G016082E2U q11EdgeS000G016082Y q11EdgeS000G016082E2LogArgument q11EdgeS000G016082E2AtanArgument q11EdgeS000G016082E2LogValue q11EdgeS000G016082E2AtanValue q11EdgeS000G016082E2
    q11EdgeS000G016082E2LogArgument_exact q11EdgeS000G016082E2AtanArgument_exact q11EdgeS000G016082E2LogValue_exact q11EdgeS000G016082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082E2U = N3.frac (2030277961087462588961) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (2030277961087462588961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2030277961087462588961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082E2LogValue.lo = N3.frac (-1976668192947) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082E2LogValue.hi = N3.frac (-988334096455) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1976668192947 : Int) * (2199023255552 : Int) = (-1976668192947 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) = N3.frac (-1976668192947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-988334096455 : Int) * (1099511627776 : Int) = (-988334096455 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) = N3.frac (-988334096455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082E2AtanValue.lo = N3.frac (1648763878701) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082E2AtanValue.hi = N3.frac (1648763878703) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1976668192947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4175691448499 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4175691448499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2030277961087462588961 : Int) * (-4175691448499 : Int) * (10996877417940278691941203312640000 : Int) = (-8477814320188903015327030737419539 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8477814320188903015327030737419539) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1648763878701 : Int) * (8591310482765842728079065088 : Int) = (373319801736102094296328125 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.lo) = N3.frac (373319801736102094296328125) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8477814320188903015327030737419539 : Int) * 8591310482765842728079065088 + (373319801736102094296328125 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (-7999964973966692334627730737419539 : Int) * 10996877417940278691941203312640000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.lo)) = N3.frac (-7999964973966692334627730737419539) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-988334096455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2087845724231 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2087845724231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2030277961087462588961 : Int) * (-2087845724231 : Int) * (5498438708970139345970601656320000 : Int) = (-4238907160056891365383397310813991 : Int) * 5000800873831521445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4238907160056891365383397310813991) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1648763878703 : Int) * (8591310482765842728079065088 : Int) = (373319801736554942404609375 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.hi) = N3.frac (373319801736554942404609375) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4238907160056891365383397310813991 : Int) * 8591310482765842728079065088 + (373319801736554942404609375 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (-3999982486945496202244447310813991 : Int) * 5498438708970139345970601656320000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.hi)) = N3.frac (-3999982486945496202244447310813991) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-799868378667 : Int) * 10996877417940278691941203312640000 ≤ (-7999964973966692334627730737419539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10532703504019938485180147733364736 rfl
  have hInt80 : (-7999964973966692334627730737419539 : Int) * 1099511627776 < ((-799868378667 : Int)+1) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464173913920340206761055579275263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.lo))) = N3.frac (-799868378667) 1099511627776 := root129_rdn_cert (-799868378667 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-799868378658 : Int)-1) * 5498438708970139345970601656320000 < (-3999982486945496202244447310813991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2895318784989444148861288509865983 rfl
  have hInt84 : (-3999982486945496202244447310813991 : Int) * 1099511627776 ≤ (-799868378658 : Int) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2603119923980695197109313146454016 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.hi))) = N3.frac (-799868378658) 1099511627776 := root129_rup_cert (-799868378658 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082E2.g.lo = N3.frac (-799868378667) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-799868378667 : Int) * 1099511627776 = (-799868378667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.lo))) = q11EdgeS000G016082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082E2.g.hi = N3.frac (-399934189329) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-799868378658 : Int) * 549755813888 = (-399934189329 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082E2AtanValue.hi))) = q11EdgeS000G016082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082E2.l.lo = N3.frac (-1976668192947) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1976668192947 : Int) * 2199023255552 = (-1976668192947 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.lo) = q11EdgeS000G016082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082E2.l.hi = N3.frac (-988334096455) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-988334096455 : Int) * 1099511627776 = (-988334096455 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082E2LogValue.hi) = q11EdgeS000G016082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082E2.a.lo = N3.frac (1648763878701) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1648763878701 : Int) * 1099511627776 = (1648763878701 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082E2AtanValue.lo = q11EdgeS000G016082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082E2.a.hi = N3.frac (1648763878703) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1648763878703 : Int) * 1099511627776 = (1648763878703 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082E2AtanValue.hi = q11EdgeS000G016082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082E2_exact : edge (q11EdgeS000G016082X - 2) q11EdgeS000G016082Y = q11EdgeS000G016082E2 := by
  rw [q11EdgeS000G016082E2U_exact]
  exact q11EdgeS000G016082E2AtU_exact

end Li2Lean.P0.Q11Data
end
