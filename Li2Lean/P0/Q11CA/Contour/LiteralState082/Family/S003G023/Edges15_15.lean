/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082E2U : Rat := ((1800412444656617234369 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082E2LogArgument : Rat := ((6065567146895795202139270368142394274828161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082E2AtanArgument : Rat := ((1800412444656617234369 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082E2U_exact : q11EdgeS003G023082X - 2 = q11EdgeS003G023082E2U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 1 - (2 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (1800412444656617234369 : Int) * 5107705122938974405000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082X - (2 : Rat)) = N3.frac (1800412444656617234369) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082E2U = N3.frac (1800412444656617234369) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1800412444656617234369 : Int) * 5107705122938974405000 = (1800412444656617234369 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X - (2 : Rat)) = q11EdgeS003G023082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082E2LogArgument_exact : q11EdgeS003G023082E2U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082E2LogArgument := by
  have hBridge1 : q11EdgeS003G023082E2U = N3.frac (1800412444656617234369) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1800412444656617234369 : Int) * (1800412444656617234369 : Int) * (26088651622897043640572477753245104025000000 : Int) = (3241484970874416815836770368142394274828161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082E2U * q11EdgeS003G023082E2U) = N3.frac (3241484970874416815836770368142394274828161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2U ^ 2) = (q11EdgeS003G023082E2U * q11EdgeS003G023082E2U) := pow_two q11EdgeS003G023082E2U
  have hBridge8 : (q11EdgeS003G023082E2U ^ 2) = N3.frac (3241484970874416815836770368142394274828161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3241484970874416815836770368142394274828161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (6065567146895795202139270368142394274828161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082E2U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (6065567146895795202139270368142394274828161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082E2LogArgument = N3.frac (6065567146895795202139270368142394274828161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6065567146895795202139270368142394274828161 : Int) * 26088651622897043640572477753245104025000000 = (6065567146895795202139270368142394274828161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082E2U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082E2AtanArgument_exact : q11EdgeS003G023082E2U / q11EdgeS003G023082Y = q11EdgeS003G023082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G023082E2U = N3.frac (1800412444656617234369) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1800412444656617234369 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (1800412444656617234369 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082E2U / q11EdgeS003G023082Y) = N3.frac (1800412444656617234369) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082E2AtanArgument = N3.frac (1800412444656617234369) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1800412444656617234369 : Int) * 1680500573050000000000 = (1800412444656617234369 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082E2U / q11EdgeS003G023082Y) = q11EdgeS003G023082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082E2LogK : Int := -2
def q11EdgeS003G023082E2LogDown : Rat := ((255634584089 : Rat) / 274877906944)
def q11EdgeS003G023082E2LogUp : Rat := ((1022538336357 : Rat) / 1099511627776)
def q11EdgeS003G023082E2LogY : Rat := ((-19243322855 : Rat) / 530512491033)
theorem q11EdgeS003G023082E2LogK_exact : logRed q11EdgeS003G023082E2LogArgument = q11EdgeS003G023082E2LogK := by
  have hBridge1 : q11EdgeS003G023082E2LogArgument = N3.frac (6065567146895795202139270368142394274828161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4121366047550587283486346215887004129578559 : Int) * 6065567146895795202139270368142394274828161 + (958210598987585315812099656732353576960603 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082E2LogArgument.num = (6065567146895795202139270368142394274828161 : Int) ∧ q11EdgeS003G023082E2LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (-4121366047550587283486346215887004129578559) (958210598987585315812099656732353576960603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6065567146895795202139270368142394274828161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6065567146895795202139270368142394274828161 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6065567146895795202139270368142394274828161 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6065567146895795202139270368142394274828161 : Int) * 4 * (6522162905724260910143119438311276006250000 : Int) = (6065567146895795202139270368142394274828161 : Int) * 26088651622897043640572477753245104025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G023082E2LogArgument / pow2z (-2 : Int)) = N3.frac (6065567146895795202139270368142394274828161) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6522162905724260910143119438311276006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6522162905724260910143119438311276006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (6065567146895795202139270368142394274828161 : Int) * 3 ≤ (4 : Int) * 6522162905724260910143119438311276006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7891950182209658034154666648817921200515517 rfl
  have hBridge43 : (q11EdgeS003G023082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6522162905724260910143119438311276006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6522162905724260910143119438311276006249999 rfl
  have hInt46 : (2 : Int) * 6522162905724260910143119438311276006250000 ≤ (6065567146895795202139270368142394274828161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5152375629238863786131572227804630811984483 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G023082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6065567146895795202139270368142394274828161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G023082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G023082E2LogDown_exact : rdn (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK) = q11EdgeS003G023082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G023082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G023082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G023082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G023082E2LogArgument = N3.frac (6065567146895795202139270368142394274828161) (26088651622897043640572477753245104025000000) := rfl
  have hInt11 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6065567146895795202139270368142394274828161 : Int) * 4 * (6522162905724260910143119438311276006250000 : Int) = (6065567146895795202139270368142394274828161 : Int) * 26088651622897043640572477753245104025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK) = N3.frac (6065567146895795202139270368142394274828161) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6522162905724260910143119438311276006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1022538336356 : Int) * 6522162905724260910143119438311276006250000 ≤ (6065567146895795202139270368142394274828161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5923267828652363618189364963879545569599936 rfl
  have hInt19 : (6065567146895795202139270368142394274828161 : Int) * 1099511627776 < ((1022538336356 : Int)+1) * 6522162905724260910143119438311276006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598895077071897291953754474431730436650063 rfl
  have hBridge20 : (rdn (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK)) = N3.frac (1022538336356) 1099511627776 := root129_rdn_cert (1022538336356 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G023082E2LogDown = N3.frac (255634584089) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1022538336356 : Int) * 274877906944 = (255634584089 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK)) = q11EdgeS003G023082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G023082E2LogUp_exact : rup (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK) = q11EdgeS003G023082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G023082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G023082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G023082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G023082E2LogArgument = N3.frac (6065567146895795202139270368142394274828161) (26088651622897043640572477753245104025000000) := rfl
  have hInt18 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6522162905724260910143119438311276006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6065567146895795202139270368142394274828161 : Int) * 4 * (6522162905724260910143119438311276006250000 : Int) = (6065567146895795202139270368142394274828161 : Int) * 26088651622897043640572477753245104025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK) = N3.frac (6065567146895795202139270368142394274828161) (6522162905724260910143119438311276006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6522162905724260910143119438311276006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1022538336357 : Int)-1) * 6522162905724260910143119438311276006250000 < (6065567146895795202139270368142394274828161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5923267828652363618189364963879545569599935 rfl
  have hInt26 : (6065567146895795202139270368142394274828161 : Int) * 1099511627776 ≤ (1022538336357 : Int) * 6522162905724260910143119438311276006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598895077071897291953754474431730436650064 rfl
  have hBridge27 : (rup (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK)) = N3.frac (1022538336357) 1099511627776 := root129_rup_cert (1022538336357 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G023082E2LogUp = N3.frac (1022538336357) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1022538336357 : Int) * 1099511627776 = (1022538336357 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G023082E2LogArgument / pow2z q11EdgeS003G023082E2LogK)) = q11EdgeS003G023082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G023082E2LogY_exact : logCoordinate q11EdgeS003G023082E2LogDown = q11EdgeS003G023082E2LogY := by
  have hBridge1 : q11EdgeS003G023082E2LogDown = N3.frac (255634584089) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((255634584089 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-19243322855 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082E2LogDown - (1 : Rat)) = N3.frac (-19243322855) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((255634584089 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (530512491033 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082E2LogDown + (1 : Rat)) = N3.frac (530512491033) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19243322855 : Int) * 274877906944 * (530512491033 : Int) = (-19243322855 : Int) * 274877906944 * (530512491033 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082E2LogDown - (1 : Rat)) / (q11EdgeS003G023082E2LogDown + (1 : Rat))) = N3.frac (-19243322855) (530512491033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082E2LogDown = ((q11EdgeS003G023082E2LogDown - (1 : Rat)) / (q11EdgeS003G023082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082E2LogDown = N3.frac (-19243322855) (530512491033) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt23 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19243322855 : Int) * 530512491033 = (-19243322855 : Int) * 530512491033 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082E2LogDown = q11EdgeS003G023082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082E2LogH0 : Rat := ((19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364 : Rat) / 19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939)
def q11EdgeS003G023082E2LogH1 : Rat := ((23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937 : Rat) / 69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651)
def q11EdgeS003G023082E2LogH2 : Rat := ((245456620115243042200719818683016268108625863173163386702108853866074784 : Rat) / 1226129589077066222856822000643688833653686548006703957903832375863528295)
def q11EdgeS003G023082E2LogH3 : Rat := ((124601074364455719751284200167206097488788899633 : Rat) / 871314900069491495423174479382557744368925993131)
def q11EdgeS003G023082E2LogH4 : Rat := ((344356809314771538626356 : Rat) / 3095878534562427959477979)
def q11EdgeS003G023082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082E2LogP1 : Rat := ((370305474501765351025 : Rat) / 281443503142038905407089)
def q11EdgeS003G023082E2LogP2 : Rat := ((137126144445977588547946489189241468550625 : Rat) / 79210445460862863220288589034777976760811453921)
def q11EdgeS003G023082E2LogP3 : Rat := ((50778561985665346323265095272901327903051396742040851108140625 : Rat) / 22293265255946658597396763648067069702794300872849162870978770470245969)
def q11EdgeS003G023082E2LogP4 : Rat := ((18803579490619110254892931848758189238106276482386704351850108430447190938187890625 : Rat) / 6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241)
def q11EdgeS003G023082E2LogP5 : Rat := ((6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625 : Rat) / 1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449)
def q11EdgeS003G023082E2LogP6 : Rat := ((2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625 : Rat) / 496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961)
theorem q11EdgeS003G023082E2LogH6_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 6 0 = q11EdgeS003G023082E2LogH6 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082E2LogH5_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 5 1 = q11EdgeS003G023082E2LogH5 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370305474501765351025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 281443503142038905407089 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH6)) = q11EdgeS003G023082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 5 0 q11EdgeS003G023082E2LogH6 q11EdgeS003G023082E2LogH5 q11EdgeS003G023082E2LogH6_exact hBridge32
theorem q11EdgeS003G023082E2LogH4_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 4 2 = q11EdgeS003G023082E2LogH4 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH4 = N3.frac (344356809314771538626356) (3095878534562427959477979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3095878534562427959477979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370305474501765351025 : Int) * (1 : Int) * (3095878534562427959477979 : Int) = (370305474501765351025 : Int) * 281443503142038905407089 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH5) = N3.frac (370305474501765351025) (3095878534562427959477979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3095878534562427959477979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3095878534562427959477979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3095878534562427959477979 + (370305474501765351025 : Int) * 9) * (3095878534562427959477979 : Int) = (344356809314771538626356 : Int) * 9 * 3095878534562427959477979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH5)) = N3.frac (344356809314771538626356) (3095878534562427959477979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3095878534562427959477979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3095878534562427959477979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344356809314771538626356 : Int) * 3095878534562427959477979 = (344356809314771538626356 : Int) * 3095878534562427959477979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH5)) = q11EdgeS003G023082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 4 1 q11EdgeS003G023082E2LogH5 q11EdgeS003G023082E2LogH4 q11EdgeS003G023082E2LogH5_exact hBridge32
theorem q11EdgeS003G023082E2LogH3_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 3 3 = q11EdgeS003G023082E2LogH3 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH3 = N3.frac (124601074364455719751284200167206097488788899633) (871314900069491495423174479382557744368925993131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E2LogH4 = N3.frac (344356809314771538626356) (3095878534562427959477979) := rfl
  have hInt19 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3095878534562427959477979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (871314900069491495423174479382557744368925993131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370305474501765351025 : Int) * (344356809314771538626356 : Int) * (871314900069491495423174479382557744368925993131 : Int) = (127517211671220405116417398269276864656614900 : Int) * 281443503142038905407089 * 3095878534562427959477979 := rfl
  have hBridge23 : ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH4) = N3.frac (127517211671220405116417398269276864656614900) (871314900069491495423174479382557744368925993131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (871314900069491495423174479382557744368925993131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (871314900069491495423174479382557744368925993131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 871314900069491495423174479382557744368925993131 + (127517211671220405116417398269276864656614900 : Int) * 7) * (871314900069491495423174479382557744368925993131 : Int) = (124601074364455719751284200167206097488788899633 : Int) * 7 * 871314900069491495423174479382557744368925993131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH4)) = N3.frac (124601074364455719751284200167206097488788899633) (871314900069491495423174479382557744368925993131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871314900069491495423174479382557744368925993131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (871314900069491495423174479382557744368925993131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124601074364455719751284200167206097488788899633 : Int) * 871314900069491495423174479382557744368925993131 = (124601074364455719751284200167206097488788899633 : Int) * 871314900069491495423174479382557744368925993131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH4)) = q11EdgeS003G023082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 3 2 q11EdgeS003G023082E2LogH4 q11EdgeS003G023082E2LogH3 q11EdgeS003G023082E2LogH4_exact hBridge32
theorem q11EdgeS003G023082E2LogH2_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 2 4 = q11EdgeS003G023082E2LogH2 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH2 = N3.frac (245456620115243042200719818683016268108625863173163386702108853866074784) (1226129589077066222856822000643688833653686548006703957903832375863528295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E2LogH3 = N3.frac (124601074364455719751284200167206097488788899633) (871314900069491495423174479382557744368925993131) := rfl
  have hInt19 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (871314900069491495423174479382557744368925993131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245225917815413244571364400128737766730737309601340791580766475172705659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370305474501765351025 : Int) * (124601074364455719751284200167206097488788899633 : Int) * (245225917815413244571364400128737766730737309601340791580766475172705659 : Int) = (46140459965959525871083710855700275577710714364519024268475738673825 : Int) * 281443503142038905407089 * 871314900069491495423174479382557744368925993131 := rfl
  have hBridge23 : ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH3) = N3.frac (46140459965959525871083710855700275577710714364519024268475738673825) (245225917815413244571364400128737766730737309601340791580766475172705659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245225917815413244571364400128737766730737309601340791580766475172705659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1226129589077066222856822000643688833653686548006703957903832375863528295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245225917815413244571364400128737766730737309601340791580766475172705659 + (46140459965959525871083710855700275577710714364519024268475738673825 : Int) * 5) * (1226129589077066222856822000643688833653686548006703957903832375863528295 : Int) = (245456620115243042200719818683016268108625863173163386702108853866074784 : Int) * 5 * 245225917815413244571364400128737766730737309601340791580766475172705659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH3)) = N3.frac (245456620115243042200719818683016268108625863173163386702108853866074784) (1226129589077066222856822000643688833653686548006703957903832375863528295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1226129589077066222856822000643688833653686548006703957903832375863528295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226129589077066222856822000643688833653686548006703957903832375863528295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245456620115243042200719818683016268108625863173163386702108853866074784 : Int) * 1226129589077066222856822000643688833653686548006703957903832375863528295 = (245456620115243042200719818683016268108625863173163386702108853866074784 : Int) * 1226129589077066222856822000643688833653686548006703957903832375863528295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH3)) = q11EdgeS003G023082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 2 3 q11EdgeS003G023082E2LogH3 q11EdgeS003G023082E2LogH2 q11EdgeS003G023082E2LogH3_exact hBridge32
theorem q11EdgeS003G023082E2LogH1_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 1 5 = q11EdgeS003G023082E2LogH1 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH1 = N3.frac (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937) (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E2LogH2 = N3.frac (245456620115243042200719818683016268108625863173163386702108853866074784) (1226129589077066222856822000643688833653686548006703957903832375863528295) := rfl
  have hInt19 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1226129589077066222856822000643688833653686548006703957903832375863528295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370305474501765351025 : Int) * (245456620115243042200719818683016268108625863173163386702108853866074784 : Int) * (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) = (18178786036274927304174911324328292648166758944861516211529132603747004315287811666532210720 : Int) * 281443503142038905407089 * 1226129589077066222856822000643688833653686548006703957903832375863528295 := rfl
  have hBridge23 : ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH2) = N3.frac (18178786036274927304174911324328292648166758944861516211529132603747004315287811666532210720) (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 + (18178786036274927304174911324328292648166758944861516211529132603747004315287811666532210720 : Int) * 3) * (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) = (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937 : Int) * 3 * 69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH2)) = N3.frac (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937) (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937 : Int) * 69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 = (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937 : Int) * 69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH2)) = q11EdgeS003G023082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 1 4 q11EdgeS003G023082E2LogH2 q11EdgeS003G023082E2LogH1 q11EdgeS003G023082E2LogH2_exact hBridge32
theorem q11EdgeS003G023082E2LogH0_exact : hsum (q11EdgeS003G023082E2LogY ^ 2) 0 6 = q11EdgeS003G023082E2LogH0 := by
  have hBridge1 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt2 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge6 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge8 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E2LogH0 = N3.frac (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364) (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E2LogH1 = N3.frac (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937) (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651) := rfl
  have hInt19 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (370305474501765351025 : Int) * (23023925909766818890207706011557049661540000055472852148995988263881854122630927246081521882937 : Int) * (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) = (8525885808909691364698258889404953295007035020737876379078733189054104723423158503889483209653689680496102762960425 : Int) * 281443503142038905407089 * 69017241371191631888710593300698164106675499889583971898353377393834321354946918303244969016651 := rfl
  have hBridge23 : ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH1) = N3.frac (8525885808909691364698258889404953295007035020737876379078733189054104723423158503889483209653689680496102762960425) (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 + (8525885808909691364698258889404953295007035020737876379078733189054104723423158503889483209653689680496102762960425 : Int) * 1) * (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) = (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364 : Int) * 1 * 19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH1)) = N3.frac (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364) (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364 : Int) * 19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 = (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364 : Int) * 19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082E2LogY ^ 2) * q11EdgeS003G023082E2LogH1)) = q11EdgeS003G023082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 0 5 q11EdgeS003G023082E2LogH1 q11EdgeS003G023082E2LogH0 q11EdgeS003G023082E2LogH1_exact hBridge32
theorem q11EdgeS003G023082E2LogP0_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082E2LogP0 := by
  have hBridge1 : q11EdgeS003G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082E2LogP1_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082E2LogP1 := by
  have hBridge1 : q11EdgeS003G023082E2LogP1 = N3.frac (370305474501765351025) (281443503142038905407089) := rfl
  have hBridge2 : q11EdgeS003G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt4 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge8 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge10 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (370305474501765351025 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 1 * 281443503142038905407089 := rfl
  have hBridge15 : (q11EdgeS003G023082E2LogP0 * (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370305474501765351025 : Int) * 281443503142038905407089 = (370305474501765351025 : Int) * 281443503142038905407089 := rfl
  have hBridge19 : (q11EdgeS003G023082E2LogP0 * (q11EdgeS003G023082E2LogY ^ 2)) = q11EdgeS003G023082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 0 q11EdgeS003G023082E2LogP0 q11EdgeS003G023082E2LogP1 q11EdgeS003G023082E2LogP0_exact hBridge19
theorem q11EdgeS003G023082E2LogP2_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082E2LogP2 := by
  have hBridge1 : q11EdgeS003G023082E2LogP2 = N3.frac (137126144445977588547946489189241468550625) (79210445460862863220288589034777976760811453921) := rfl
  have hBridge2 : q11EdgeS003G023082E2LogP1 = N3.frac (370305474501765351025) (281443503142038905407089) := rfl
  have hBridge3 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt4 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge8 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge10 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge9.trans hBridge8
  have hInt11 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79210445460862863220288589034777976760811453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370305474501765351025 : Int) * (370305474501765351025 : Int) * (79210445460862863220288589034777976760811453921 : Int) = (137126144445977588547946489189241468550625 : Int) * 281443503142038905407089 * 281443503142038905407089 := rfl
  have hBridge15 : (q11EdgeS003G023082E2LogP1 * (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (137126144445977588547946489189241468550625) (79210445460862863220288589034777976760811453921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79210445460862863220288589034777976760811453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79210445460862863220288589034777976760811453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137126144445977588547946489189241468550625 : Int) * 79210445460862863220288589034777976760811453921 = (137126144445977588547946489189241468550625 : Int) * 79210445460862863220288589034777976760811453921 := rfl
  have hBridge19 : (q11EdgeS003G023082E2LogP1 * (q11EdgeS003G023082E2LogY ^ 2)) = q11EdgeS003G023082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 1 q11EdgeS003G023082E2LogP1 q11EdgeS003G023082E2LogP2 q11EdgeS003G023082E2LogP1_exact hBridge19
theorem q11EdgeS003G023082E2LogP3_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082E2LogP3 := by
  have hBridge1 : q11EdgeS003G023082E2LogP3 = N3.frac (50778561985665346323265095272901327903051396742040851108140625) (22293265255946658597396763648067069702794300872849162870978770470245969) := rfl
  have hBridge2 : q11EdgeS003G023082E2LogP2 = N3.frac (137126144445977588547946489189241468550625) (79210445460862863220288589034777976760811453921) := rfl
  have hBridge3 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt4 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge8 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge10 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge9.trans hBridge8
  have hInt11 : (79210445460862863220288589034777976760811453921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22293265255946658597396763648067069702794300872849162870978770470245969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137126144445977588547946489189241468550625 : Int) * (370305474501765351025 : Int) * (22293265255946658597396763648067069702794300872849162870978770470245969 : Int) = (50778561985665346323265095272901327903051396742040851108140625 : Int) * 79210445460862863220288589034777976760811453921 * 281443503142038905407089 := rfl
  have hBridge15 : (q11EdgeS003G023082E2LogP2 * (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (50778561985665346323265095272901327903051396742040851108140625) (22293265255946658597396763648067069702794300872849162870978770470245969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22293265255946658597396763648067069702794300872849162870978770470245969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22293265255946658597396763648067069702794300872849162870978770470245969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50778561985665346323265095272901327903051396742040851108140625 : Int) * 22293265255946658597396763648067069702794300872849162870978770470245969 = (50778561985665346323265095272901327903051396742040851108140625 : Int) * 22293265255946658597396763648067069702794300872849162870978770470245969 := rfl
  have hBridge19 : (q11EdgeS003G023082E2LogP2 * (q11EdgeS003G023082E2LogY ^ 2)) = q11EdgeS003G023082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 2 q11EdgeS003G023082E2LogP2 q11EdgeS003G023082E2LogP3 q11EdgeS003G023082E2LogP2_exact hBridge19
theorem q11EdgeS003G023082E2LogP4_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082E2LogP4 := by
  have hBridge1 : q11EdgeS003G023082E2LogP4 = N3.frac (18803579490619110254892931848758189238106276482386704351850108430447190938187890625) (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241) := rfl
  have hBridge2 : q11EdgeS003G023082E2LogP3 = N3.frac (50778561985665346323265095272901327903051396742040851108140625) (22293265255946658597396763648067069702794300872849162870978770470245969) := rfl
  have hBridge3 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt4 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge8 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge10 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge9.trans hBridge8
  have hInt11 : (22293265255946658597396763648067069702794300872849162870978770470245969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50778561985665346323265095272901327903051396742040851108140625 : Int) * (370305474501765351025 : Int) * (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 : Int) = (18803579490619110254892931848758189238106276482386704351850108430447190938187890625 : Int) * 22293265255946658597396763648067069702794300872849162870978770470245969 * 281443503142038905407089 := rfl
  have hBridge15 : (q11EdgeS003G023082E2LogP3 * (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (18803579490619110254892931848758189238106276482386704351850108430447190938187890625) (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18803579490619110254892931848758189238106276482386704351850108430447190938187890625 : Int) * 6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 = (18803579490619110254892931848758189238106276482386704351850108430447190938187890625 : Int) * 6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 := rfl
  have hBridge19 : (q11EdgeS003G023082E2LogP3 * (q11EdgeS003G023082E2LogY ^ 2)) = q11EdgeS003G023082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 3 q11EdgeS003G023082E2LogP3 q11EdgeS003G023082E2LogP4 q11EdgeS003G023082E2LogP3_exact hBridge19
theorem q11EdgeS003G023082E2LogP5_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082E2LogP5 := by
  have hBridge1 : q11EdgeS003G023082E2LogP5 = N3.frac (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625) (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449) := rfl
  have hBridge2 : q11EdgeS003G023082E2LogP4 = N3.frac (18803579490619110254892931848758189238106276482386704351850108430447190938187890625) (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241) := rfl
  have hBridge3 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt4 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge8 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge10 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge9.trans hBridge8
  have hInt11 : (6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18803579490619110254892931848758189238106276482386704351850108430447190938187890625 : Int) * (370305474501765351025 : Int) * (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 : Int) = (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625 : Int) * 6274294670108330171700963027336196736970499989962179263486670672166756486813356209385906274241 * 281443503142038905407089 := rfl
  have hBridge15 : (q11EdgeS003G023082E2LogP4 * (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625) (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625 : Int) * 1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 = (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625 : Int) * 1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 := rfl
  have hBridge19 : (q11EdgeS003G023082E2LogP4 * (q11EdgeS003G023082E2LogY ^ 2)) = q11EdgeS003G023082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 4 q11EdgeS003G023082E2LogP4 q11EdgeS003G023082E2LogP5 q11EdgeS003G023082E2LogP4_exact hBridge19
theorem q11EdgeS003G023082E2LogP6_exact : (q11EdgeS003G023082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082E2LogP6 := by
  have hBridge1 : q11EdgeS003G023082E2LogP6 = N3.frac (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625) (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961) := rfl
  have hBridge2 : q11EdgeS003G023082E2LogP5 = N3.frac (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625) (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449) := rfl
  have hBridge3 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hInt4 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge8 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge10 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge9.trans hBridge8
  have hInt11 : (1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6963068425605372840033376499123626750082198608587034331750184118187107837121818097775827266857431640625 : Int) * (370305474501765351025 : Int) * (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 : Int) = (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625 : Int) * 1765859471700711780147830294813580765466038914055548398762971392195043324360429624806679727468552921771520545379494449 * 281443503142038905407089 := rfl
  have hBridge15 : (q11EdgeS003G023082E2LogP5 * (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625) (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625 : Int) * 496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 = (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625 : Int) * 496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 := rfl
  have hBridge19 : (q11EdgeS003G023082E2LogP5 * (q11EdgeS003G023082E2LogY ^ 2)) = q11EdgeS003G023082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2LogY ^ 2) 5 q11EdgeS003G023082E2LogP5 q11EdgeS003G023082E2LogP6 q11EdgeS003G023082E2LogP5_exact hBridge19
def q11EdgeS003G023082E2LogPositive : QI := ⟨((-802023565253 : Rat) / 549755813888), ((-200505891313 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082E2LogPositive_exact : logPos q11EdgeS003G023082E2LogArgument q11EdgeS003G023082E2LogK = q11EdgeS003G023082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082E2LogArgument q11EdgeS003G023082E2LogK q11EdgeS003G023082E2LogDown q11EdgeS003G023082E2LogUp q11EdgeS003G023082E2LogY q11EdgeS003G023082E2LogH0 q11EdgeS003G023082E2LogP6 q11EdgeS003G023082E2LogPositive
    q11EdgeS003G023082E2LogDown_exact q11EdgeS003G023082E2LogUp_exact q11EdgeS003G023082E2LogY_exact q11EdgeS003G023082E2LogH0_exact q11EdgeS003G023082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E2LogDown = N3.frac (255634584089) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G023082E2LogUp = N3.frac (1022538336357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082E2LogY = N3.frac (-19243322855) (530512491033) := rfl
  have hBridge7 : q11EdgeS003G023082E2LogH0 = N3.frac (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364) (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939) := rfl
  have hBridge8 : q11EdgeS003G023082E2LogP6 = N3.frac (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625) (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (255634584089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255634584088 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (530512491033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530512491032 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19243322855 : Int) * 1 < (0 : Int) * 530512491033 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19243322854 rfl
  have hBridge16 : q11EdgeS003G023082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082E2LogY) = N3.frac (19243322855) (530512491033) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19243322855) (530512491033))
  have hInt18 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19243322855 : Int) * (19432980074516739272990831501838793373421435089631770262771764047334530672688149031377366485363735829167222101937399364 : Int) * (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) = (-373955109608707571932020552044788427048383251407210018231705242740739875924438382543150188617511000669595980691073096960523664220 : Int) * 530512491033 * 19424454188707829581626133242949388420126428054611032386392685314145476567964725872873477002154082139486725999174438939 := rfl
  have hBridge22 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0) = N3.frac (-373955109608707571932020552044788427048383251407210018231705242740739875924438382543150188617511000669595980691073096960523664220) (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-373955109608707571932020552044788427048383251407210018231705242740739875924438382543150188617511000669595980691073096960523664220 : Int) * (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) = (-747910219217415143864041104089576854096766502814420036463410485481479751848876765086300377235022001339191961382146193921047328440 : Int) * 1 * 10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) = N3.frac (-747910219217415143864041104089576854096766502814420036463410485481479751848876765086300377235022001339191961382146193921047328440) (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263659230911485898406167726559081660566568366509948844584832263182710056885568169653287441046586916085115401149702748184922370038691433416039460676566713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19243322855 : Int) * (2578462357332057799260259661533783520087020275841036550914465040206906424985043896961613645312451454418723817038144775390625 : Int) * (263659230911485898406167726559081660566568366509948844584832263182710056885568169653287441046586916085115401149702748184922370038691433416039460676566713 : Int) = (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * 530512491033 * 496989675771998437461280771469826513675931697447333240206535054526914805642493309487570881405499417352519830446498560917367575287531360748961 := rfl
  have hBridge32 : ((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) = N3.frac (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375) (263659230911485898406167726559081660566568366509948844584832263182710056885568169653287441046586916085115401149702748184922370038691433416039460676566713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (530512491033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19243322855 : Int) * (-19243322855 : Int) * (281443503142038905407089 : Int) = (370305474501765351025 : Int) * 530512491033 * 530512491033 := rfl
  have hBridge37 : (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) = N3.frac (370305474501765351025) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082E2LogY ^ 2) = (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogY) := pow_two q11EdgeS003G023082E2LogY
  have hBridge39 : (q11EdgeS003G023082E2LogY ^ 2) = N3.frac (370305474501765351025) (281443503142038905407089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 281443503142038905407089 - (370305474501765351025 : Int) * 1) * (281443503142038905407089 : Int) = (281073197667537140056064 : Int) * 1 * 281443503142038905407089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2)) = N3.frac (281073197667537140056064) (281443503142038905407089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (263659230911485898406167726559081660566568366509948844584832263182710056885568169653287441046586916085115401149702748184922370038691433416039460676566713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281443503142038905407089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (263312324852118899455577917164385867946744430038317066826652440391380806947359153884205009737615180712844250470733603238385941126475230536545006715404288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (281073197667537140056064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * 281443503142038905407089 * (263312324852118899455577917164385867946744430038317066826652440391380806947359153884205009737615180712844250470733603238385941126475230536545006715404288 : Int) = (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * 263659230911485898406167726559081660566568366509948844584832263182710056885568169653287441046586916085115401149702748184922370038691433416039460676566713 * (281073197667537140056064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))) = N3.frac (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375) (263312324852118899455577917164385867946744430038317066826652440391380806947359153884205009737615180712844250470733603238385941126475230536545006715404288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (263312324852118899455577917164385867946744430038317066826652440391380806947359153884205009737615180712844250470733603238385941126475230536545006715404288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * (131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 : Int) = (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * 1 * 263312324852118899455577917164385867946744430038317066826652440391380806947359153884205009737615180712844250470733603238385941126475230536545006715404288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2)))) = N3.frac (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375) (131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G023082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G023082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G023082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G023082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1022538336357 : Int) * 274877906944 - (255634584089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G023082E2LogUp - q11EdgeS003G023082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1022538336356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (255634584089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1022538336356 : Int) = (1 : Int) * 1099511627776 * (255634584089 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082E2LogUp - q11EdgeS003G023082E2LogDown) / q11EdgeS003G023082E2LogDown) = N3.frac (1) (1022538336356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1448217786686653947005678544404122273707094365210743867546588422152594438210475346363127553556883493920643377589034817811122676195613767950997536934723584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-747910219217415143864041104089576854096766502814420036463410485481479751848876765086300377235022001339191961382146193921047328440 : Int) * 131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 - (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * 10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987) * (1448217786686653947005678544404122273707094365210743867546588422152594438210475346363127553556883493920643377589034817811122676195613767950997536934723584 : Int) = (-105108758441833781204389093889538236824631898099398512750966186387777449673896466439916128063156364931342036575093074948771763285677560557539741278408205 : Int) * 10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 * 131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) = N3.frac (-105108758441833781204389093889538236824631898099398512750966186387777449673896466439916128063156364931342036575093074948771763285677560557539741278408205) (1448217786686653947005678544404122273707094365210743867546588422152594438210475346363127553556883493920643377589034817811122676195613767950997536934723584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1448217786686653947005678544404122273707094365210743867546588422152594438210475346363127553556883493920643377589034817811122676195613767950997536934723584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (690564053862883542540396949960766922811076338391658719800276003910348147492635415250362183359567400894471825403706940560876215074355014777659195392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-105108758441833781204389093889538236824631898099398512750966186387777449673896466439916128063156364931342036575093074948771763285677560557539741278408205 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1448217786686653947005678544404122273707094365210743867546588422152594438210475346363127553556883493920643377589034817811122676195613767950997536934723584) * (690564053862883542540396949960766922811076338391658719800276003910348147492635415250362183359567400894471825403706940560876215074355014777659195392000000000000000000000 : Int) = (-1007444815539870619083366050102402591664301541590729822251652380295686294497255672766030963695519566371843923298104093898490948853593765552031866018481985578310776244337 : Int) * 1448217786686653947005678544404122273707094365210743867546588422152594438210475346363127553556883493920643377589034817811122676195613767950997536934723584 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogK : Rat) * L2.hi)) = N3.frac (-1007444815539870619083366050102402591664301541590729822251652380295686294497255672766030963695519566371843923298104093898490948853593765552031866018481985578310776244337) (690564053862883542540396949960766922811076338391658719800276003910348147492635415250362183359567400894471825403706940560876215074355014777659195392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-747910219217415143864041104089576854096766502814420036463410485481479751848876765086300377235022001339191961382146193921047328440 : Int) * 131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 + (49618183611605164672685956838027620766712908862940223007102696258312056336761038255579684918520960688893818768342969763073255615234375 : Int) * 10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987) * (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 : Int) = (-35036252813944593370929684811408204675180282554263618627760730467697514505879049585683629551471174436196322789210646597702583460710741923309372581083985 : Int) * 10304915578607781730779326153608650634705155700048154953189022058937392925819898249693093566048799222708797181859557503029043533987 * 131656162426059449727788958582192933973372215019158533413326220195690403473679576942102504868807590356422125235366801619192970563237615268272503357702144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) = N3.frac (-35036252813944593370929684811408204675180282554263618627760730467697514505879049585683629551471174436196322789210646597702583460710741923309372581083985) (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1022538336356 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-35036252813944593370929684811408204675180282554263618627760730467697514505879049585683629551471174436196322789210646597702583460710741923309372581083985 : Int) * 1022538336356 + (1 : Int) * 482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528) * (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 : Int) = (-35036252813472494433349297187463634196005171867770303573528252482107250392285890256319381903807393327895014964126865217141689978678302852198605333199697 : Int) * 482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 * 1022538336356 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogUp - q11EdgeS003G023082E2LogDown) / q11EdgeS003G023082E2LogDown)) = N3.frac (-35036252813472494433349297187463634196005171867770303573528252482107250392285890256319381903807393327895014964126865217141689978678302852198605333199697) (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (230188017954294514180132316653588974270358779463886239933425334636782715830878471750120727786522466964823941801235646853625405024785004925886398464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-35036252813472494433349297187463634196005171867770303573528252482107250392285890256319381903807393327895014964126865217141689978678302852198605333199697 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528) * (230188017954294514180132316653588974270358779463886239933425334636782715830878471750120727786522466964823941801235646853625405024785004925886398464000000000000000000000 : Int) = (-335814938513065091871369940567625865583951563352773409146770107741353021883229693752505651529285290084753351313692625433956799549323900696183611751109948394079781524101 : Int) * 482739262228884649001892848134707424569031455070247955848862807384198146070158448787709184518961164640214459196344939270374225398537922650332512311574528 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogUp - q11EdgeS003G023082E2LogDown) / q11EdgeS003G023082E2LogDown)) + ((q11EdgeS003G023082E2LogK : Rat) * L2.lo)) = N3.frac (-335814938513065091871369940567625865583951563352773409146770107741353021883229693752505651529285290084753351313692625433956799549323900696183611751109948394079781524101) (230188017954294514180132316653588974270358779463886239933425334636782715830878471750120727786522466964823941801235646853625405024785004925886398464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (690564053862883542540396949960766922811076338391658719800276003910348147492635415250362183359567400894471825403706940560876215074355014777659195392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1604047130506 : Int) * 690564053862883542540396949960766922811076338391658719800276003910348147492635415250362183359567400894471825403706940560876215074355014777659195392000000000000000000000 ≤ (-1007444815539870619083366050102402591664301541590729822251652380295686294497255672766030963695519566371843923298104093898490948853593765552031866018481985578310776244337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613966573987054377414406764889358805924101405544755334587355411283400272146514503452433366714286657167430245010462115067620613275585733938509764610961691186913228095488 rfl
  have hInt115 : (-1007444815539870619083366050102402591664301541590729822251652380295686294497255672766030963695519566371843923298104093898490948853593765552031866018481985578310776244337 : Int) * 1099511627776 < ((-1604047130506 : Int)+1) * 690564053862883542540396949960766922811076338391658719800276003910348147492635415250362183359567400894471825403706940560876215074355014777659195392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76597479875829165125990185071408116886974932846903385212920592626947875346120911797928816645280743727041580393244825493255601798769280839149430781038308813086771904511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogK : Rat) * L2.hi))) = N3.frac (-1604047130506) 1099511627776 := root129_rdn_cert (-1604047130506 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (230188017954294514180132316653588974270358779463886239933425334636782715830878471750120727786522466964823941801235646853625405024785004925886398464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1604047130504 : Int)-1) * 230188017954294514180132316653588974270358779463886239933425334636782715830878471750120727786522466964823941801235646853625405024785004925886398464000000000000000000000 < (-335814938513065091871369940567625865583951563352773409146770107741353021883229693752505651529285290084753351313692625433956799549323900696183611751109948394079781524101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221983505771325844820725412103716071532966225910801804246741874215019910245392201689690312659990316405793810658463629234330301197745062350538410797982294825259314970623 rfl
  have hInt119 : (-335814938513065091871369940567625865583951563352773409146770107741353021883229693752505651529285290084753351313692625433956799549323900696183611751109948394079781524101 : Int) * 1099511627776 ≤ (-1604047130504 : Int) * 230188017954294514180132316653588974270358779463886239933425334636782715830878471750120727786522466964823941801235646853625405024785004925886398464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8204512182968669359406904549872902737392553553084435686683460421762805585486270060430415126532150559030131142772017619295103827039942575347987666017705174740685029376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogUp - q11EdgeS003G023082E2LogDown) / q11EdgeS003G023082E2LogDown)) + ((q11EdgeS003G023082E2LogK : Rat) * L2.lo))) = N3.frac (-1604047130504) 1099511627776 := root129_rup_cert (-1604047130504 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082E2LogPositive.lo = N3.frac (-802023565253) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G023082E2LogPositive.hi = N3.frac (-200505891313) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1604047130506 : Int) * 549755813888 = (-802023565253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogK : Rat) * L2.hi))) = q11EdgeS003G023082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1604047130504 : Int) * 137438953472 = (-200505891313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082E2LogY * q11EdgeS003G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E2LogY) * q11EdgeS003G023082E2LogP6) / ((1 : Rat) - (q11EdgeS003G023082E2LogY ^ 2))))) + ((q11EdgeS003G023082E2LogUp - q11EdgeS003G023082E2LogDown) / q11EdgeS003G023082E2LogDown)) + ((q11EdgeS003G023082E2LogK : Rat) * L2.lo))) = q11EdgeS003G023082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082E2LogValue : QI := ⟨((-802023565253 : Rat) / 549755813888), ((-200505891313 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082E2LogValue_exact : logI q11EdgeS003G023082E2LogArgument = q11EdgeS003G023082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082E2LogArgument q11EdgeS003G023082E2LogK q11EdgeS003G023082E2LogPositive q11EdgeS003G023082E2LogValue q11EdgeS003G023082E2LogK_exact q11EdgeS003G023082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E2LogArgument = N3.frac (6065567146895795202139270368142394274828161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (6065567146895795202139270368142394274828161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6065567146895795202139270368142394274828160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082E2LogPositive.lo = N3.frac (-802023565253) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G023082E2LogPositive.hi = N3.frac (-200505891313) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G023082E2LogValue.lo = N3.frac (-802023565253) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G023082E2LogValue.hi = N3.frac (-200505891313) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-802023565253 : Int) * 549755813888 = (-802023565253 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G023082E2LogPositive.lo = q11EdgeS003G023082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-200505891313 : Int) * 137438953472 = (-200505891313 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G023082E2LogPositive.hi = q11EdgeS003G023082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082E2AtanMagnitude : Rat := ((1800412444656617234369 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082E2AtanReduced : Rat := ((1680500573050000000000 : Rat) / 1800412444656617234369)
def q11EdgeS003G023082E2AtanRatio : Rat := ((1320764958230148296893 : Rat) / 12243151497776468937476)
def q11EdgeS003G023082E2AtanDown : Rat := ((118612959203 : Rat) / 1099511627776)
def q11EdgeS003G023082E2AtanUp : Rat := ((29653239801 : Rat) / 274877906944)
def q11EdgeS003G023082E2AtanIndex : Nat := 3
theorem q11EdgeS003G023082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082E2AtanArgument = q11EdgeS003G023082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082E2AtanArgument = N3.frac (1800412444656617234369) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (1800412444656617234369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1800412444656617234369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082E2AtanMagnitude = N3.frac (1800412444656617234369) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1800412444656617234369 : Int) * 1680500573050000000000 = (1800412444656617234369 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082E2AtanArgument = q11EdgeS003G023082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082E2AtanMagnitude = q11EdgeS003G023082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G023082E2AtanMagnitude = N3.frac (1800412444656617234369) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (1800412444656617234369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119911871606617234368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (1800412444656617234369 : Int) = (1680500573050000000000 : Int) * 1 * (1800412444656617234369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082E2AtanMagnitude) = N3.frac (1680500573050000000000) (1800412444656617234369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082E2AtanReduced = N3.frac (1680500573050000000000) (1800412444656617234369) := rfl
  have hInt14 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 1800412444656617234369 = (1680500573050000000000 : Int) * 1800412444656617234369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082E2AtanMagnitude) = q11EdgeS003G023082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082E2AtanIndex_exact : atIdx q11EdgeS003G023082E2AtanReduced = q11EdgeS003G023082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G023082E2AtanReduced = N3.frac (1680500573050000000000) (1800412444656617234369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1800412444656617234369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1800412444656617234368 rfl
  have hInt12 : (1 : Int) * 1800412444656617234369 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11643592139743382765631 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1800412444656617234369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1800412444656617234368 rfl
  have hInt24 : (3 : Int) * 1800412444656617234369 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8042767250430148296893 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1800412444656617234369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1800412444656617234368 rfl
  have hInt36 : (5 : Int) * 1800412444656617234369 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4441942361116913828155 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G023082E2AtanIndex]
theorem q11EdgeS003G023082E2AtanRatio_exact : (q11EdgeS003G023082E2AtanReduced - (q11EdgeS003G023082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082E2AtanReduced * ((q11EdgeS003G023082E2AtanIndex : Rat) / 4)) = q11EdgeS003G023082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G023082E2AtanReduced = N3.frac (1680500573050000000000) (1800412444656617234369) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G023082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G023082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G023082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7201649778626468937476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (3 : Int) * 1800412444656617234369) * (7201649778626468937476 : Int) = (1320764958230148296893 : Int) * 1800412444656617234369 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082E2AtanReduced - ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1320764958230148296893) (7201649778626468937476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (3 : Int) * (1800412444656617234369 : Int) = (1260375429787500000000 : Int) * 1800412444656617234369 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082E2AtanReduced * ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1260375429787500000000) (1800412444656617234369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1800412444656617234369 + (1260375429787500000000 : Int) * 1) * (1800412444656617234369 : Int) = (3060787874444117234369 : Int) * 1 * 1800412444656617234369 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082E2AtanReduced * ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3060787874444117234369) (1800412444656617234369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7201649778626468937476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1800412444656617234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12243151497776468937476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3060787874444117234369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1320764958230148296893 : Int) * 1800412444656617234369 * (12243151497776468937476 : Int) = (1320764958230148296893 : Int) * 7201649778626468937476 * (3060787874444117234369 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082E2AtanReduced - ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082E2AtanReduced * ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1320764958230148296893) (12243151497776468937476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082E2AtanRatio = N3.frac (1320764958230148296893) (12243151497776468937476) := rfl
  have hInt35 : (12243151497776468937476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12243151497776468937476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1320764958230148296893 : Int) * 12243151497776468937476 = (1320764958230148296893 : Int) * 12243151497776468937476 := rfl
  have hBridge38 : ((q11EdgeS003G023082E2AtanReduced - ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082E2AtanReduced * ((q11EdgeS003G023082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082E2AtanDown_exact : rdn q11EdgeS003G023082E2AtanRatio = q11EdgeS003G023082E2AtanDown := by
  have hBridge1 : q11EdgeS003G023082E2AtanRatio = N3.frac (1320764958230148296893) (12243151497776468937476) := rfl
  have hInt2 : 0 < (12243151497776468937476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118612959203 : Int) * 12243151497776468937476 ≤ (1320764958230148296893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11222346660459007508340 rfl
  have hInt4 : (1320764958230148296893 : Int) * 1099511627776 < ((118612959203 : Int)+1) * 12243151497776468937476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020804837317461429135 rfl
  have hBridge5 : (rdn q11EdgeS003G023082E2AtanRatio) = N3.frac (118612959203) 1099511627776 := root129_rdn_cert (118612959203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118612959203 : Int) * 1099511627776 = (118612959203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082E2AtanRatio) = q11EdgeS003G023082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082E2AtanUp_exact : rup q11EdgeS003G023082E2AtanRatio = q11EdgeS003G023082E2AtanUp := by
  have hBridge1 : q11EdgeS003G023082E2AtanRatio = N3.frac (1320764958230148296893) (12243151497776468937476) := rfl
  have hInt2 : 0 < (12243151497776468937476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118612959204 : Int)-1) * 12243151497776468937476 < (1320764958230148296893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11222346660459007508339 rfl
  have hInt4 : (1320764958230148296893 : Int) * 1099511627776 ≤ (118612959204 : Int) * 12243151497776468937476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1020804837317461429136 rfl
  have hBridge5 : (rup q11EdgeS003G023082E2AtanRatio) = N3.frac (118612959204) 1099511627776 := root129_rup_cert (118612959204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082E2AtanUp = N3.frac (29653239801) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118612959204 : Int) * 274877906944 = (29653239801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082E2AtanRatio) = q11EdgeS003G023082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082E2AtanH0 : Rat := ((8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G023082E2AtanH1 : Rat := ((2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G023082E2AtanH2 : Rat := ((1214338117511782141687073998953652010265716267982775880347246966522809543613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G023082E2AtanH3 : Rat := ((143391483942282263977357122065072393031388255906159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G023082E2AtanH4 : Rat := ((13171562708942888040211055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082E2AtanP1 : Rat := ((14069034090892542395209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082E2AtanP2 : Rat := ((197937720250696546870727979276865418746153681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082E2AtanP3 : Rat := ((2784792534080600871104320443457658008995027170977220065995752114329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082E2AtanP4 : Rat := ((39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082E2AtanP5 : Rat := ((551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082E2AtanP6 : Rat := ((7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082E2AtanH6_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 6 0 = q11EdgeS003G023082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082E2AtanH5_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 5 1 = q11EdgeS003G023082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14069034090892542395209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH6)) = q11EdgeS003G023082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E2AtanDown ^ 2) 5 0 q11EdgeS003G023082E2AtanH6 q11EdgeS003G023082E2AtanH5 q11EdgeS003G023082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00bd328f2ed4ff04 : q11EdgeS003G023082E2AtanH4 = N3.frac (13171562708942888040211055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanH4_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 4 2 = q11EdgeS003G023082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH4 = N3.frac (13171562708942888040211055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_00bd328f2ed4ff04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14069034090892542395209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14069034090892542395209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH5) = N3.frac (-14069034090892542395209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14069034090892542395209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13171562708942888040211055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH5)) = N3.frac (13171562708942888040211055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13171562708942888040211055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13171562708942888040211055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH5)) = q11EdgeS003G023082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E2AtanDown ^ 2) 4 1 q11EdgeS003G023082E2AtanH5 q11EdgeS003G023082E2AtanH4 q11EdgeS003G023082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e93c602cc47b08d : q11EdgeS003G023082E2AtanH3 = N3.frac (143391483942282263977357122065072393031388255906159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanH3_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 3 3 = q11EdgeS003G023082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH3 = N3.frac (143391483942282263977357122065072393031388255906159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e93c602cc47b08d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E2AtanH4 = N3.frac (13171562708942888040211055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_00bd328f2ed4ff04
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14069034090892542395209 : Int) * (13171562708942888040211055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-185311164782446417829668053405660844935580835495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH4) = N3.frac (-185311164782446417829668053405660844935580835495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-185311164782446417829668053405660844935580835495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143391483942282263977357122065072393031388255906159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH4)) = N3.frac (143391483942282263977357122065072393031388255906159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143391483942282263977357122065072393031388255906159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143391483942282263977357122065072393031388255906159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH4)) = q11EdgeS003G023082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E2AtanDown ^ 2) 3 2 q11EdgeS003G023082E2AtanH4 q11EdgeS003G023082E2AtanH3 q11EdgeS003G023082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce52eb120b39f57b : q11EdgeS003G023082E2AtanH2 = N3.frac (1214338117511782141687073998953652010265716267982775880347246966522809543613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanH2_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 2 4 = q11EdgeS003G023082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH2 = N3.frac (1214338117511782141687073998953652010265716267982775880347246966522809543613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce52eb120b39f57b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E2AtanH3 = N3.frac (143391483942282263977357122065072393031388255906159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e93c602cc47b08d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14069034090892542395209 : Int) * (143391483942282263977357122065072393031388255906159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2017379675927639742830233812238104240546014510405611526205226194595192231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH3) = N3.frac (-2017379675927639742830233812238104240546014510405611526205226194595192231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2017379675927639742830233812238104240546014510405611526205226194595192231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214338117511782141687073998953652010265716267982775880347246966522809543613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH3)) = N3.frac (1214338117511782141687073998953652010265716267982775880347246966522809543613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214338117511782141687073998953652010265716267982775880347246966522809543613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214338117511782141687073998953652010265716267982775880347246966522809543613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH3)) = q11EdgeS003G023082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E2AtanDown ^ 2) 2 3 q11EdgeS003G023082E2AtanH3 q11EdgeS003G023082E2AtanH2 q11EdgeS003G023082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98d0b3fe8c9a5433 : q11EdgeS003G023082E2AtanH1 = N3.frac (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanH1_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 1 5 = q11EdgeS003G023082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH1 = N3.frac (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98d0b3fe8c9a5433
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E2AtanH2 = N3.frac (1214338117511782141687073998953652010265716267982775880347246966522809543613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce52eb120b39f57b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14069034090892542395209 : Int) * (1214338117511782141687073998953652010265716267982775880347246966522809543613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17084564373143537180046208343651127297606310657537689647796521912660261629817966635358471167750117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH2) = N3.frac (-17084564373143537180046208343651127297606310657537689647796521912660261629817966635358471167750117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17084564373143537180046208343651127297606310657537689647796521912660261629817966635358471167750117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH2)) = N3.frac (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH2)) = q11EdgeS003G023082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E2AtanDown ^ 2) 1 4 q11EdgeS003G023082E2AtanH2 q11EdgeS003G023082E2AtanH1 q11EdgeS003G023082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ddb019244879ebdc : q11EdgeS003G023082E2AtanH0 = N3.frac (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanH0_exact : hsum (-q11EdgeS003G023082E2AtanDown ^ 2) 0 6 = q11EdgeS003G023082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge8 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (-14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E2AtanH0 = N3.frac (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddb019244879ebdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E2AtanH1 = N3.frac (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98d0b3fe8c9a5433
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14069034090892542395209 : Int) * (2449980462115507607986203862282181565068517412664396259641036535122003521646821868641162739243995163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-34468858643523741484284086231792546250787229771662067523856237883622861262754461086319608026461093333457705614654430374067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH1) = N3.frac (-34468858643523741484284086231792546250787229771662067523856237883622861262754461086319608026461093333457705614654430374067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-34468858643523741484284086231792546250787229771662067523856237883622861262754461086319608026461093333457705614654430374067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH1)) = N3.frac (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082E2AtanDown ^ 2)) * q11EdgeS003G023082E2AtanH1)) = q11EdgeS003G023082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E2AtanDown ^ 2) 0 5 q11EdgeS003G023082E2AtanH1 q11EdgeS003G023082E2AtanH0 q11EdgeS003G023082E2AtanH1_exact hBridge33
theorem q11EdgeS003G023082E2AtanP0_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c5c108ed92b28b9f : q11EdgeS003G023082E2AtanP1 = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanP1_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP1 = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c5c108ed92b28b9f
  have hBridge2 : q11EdgeS003G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge10 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14069034090892542395209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E2AtanP0 * (q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14069034090892542395209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14069034090892542395209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E2AtanP0 * (q11EdgeS003G023082E2AtanDown ^ 2)) = q11EdgeS003G023082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2AtanDown ^ 2) 0 q11EdgeS003G023082E2AtanP0 q11EdgeS003G023082E2AtanP1 q11EdgeS003G023082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3aaa6cec4326ee91 : q11EdgeS003G023082E2AtanP2 = N3.frac (197937720250696546870727979276865418746153681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanP2_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP2 = N3.frac (197937720250696546870727979276865418746153681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3aaa6cec4326ee91
  have hBridge2 : q11EdgeS003G023082E2AtanP1 = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c5c108ed92b28b9f
  have hBridge3 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge10 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14069034090892542395209 : Int) * (14069034090892542395209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (197937720250696546870727979276865418746153681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E2AtanP1 * (q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (197937720250696546870727979276865418746153681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197937720250696546870727979276865418746153681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (197937720250696546870727979276865418746153681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E2AtanP1 * (q11EdgeS003G023082E2AtanDown ^ 2)) = q11EdgeS003G023082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2AtanDown ^ 2) 1 q11EdgeS003G023082E2AtanP1 q11EdgeS003G023082E2AtanP2 q11EdgeS003G023082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c542bb467a518122 : q11EdgeS003G023082E2AtanP3 = N3.frac (2784792534080600871104320443457658008995027170977220065995752114329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanP3_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP3 = N3.frac (2784792534080600871104320443457658008995027170977220065995752114329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c542bb467a518122
  have hBridge2 : q11EdgeS003G023082E2AtanP2 = N3.frac (197937720250696546870727979276865418746153681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3aaa6cec4326ee91
  have hBridge3 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge10 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197937720250696546870727979276865418746153681 : Int) * (14069034090892542395209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2784792534080600871104320443457658008995027170977220065995752114329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E2AtanP2 * (q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (2784792534080600871104320443457658008995027170977220065995752114329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2784792534080600871104320443457658008995027170977220065995752114329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2784792534080600871104320443457658008995027170977220065995752114329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E2AtanP2 * (q11EdgeS003G023082E2AtanDown ^ 2)) = q11EdgeS003G023082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2AtanDown ^ 2) 2 q11EdgeS003G023082E2AtanP2 q11EdgeS003G023082E2AtanP3 q11EdgeS003G023082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8e2b7959dac4d74 : q11EdgeS003G023082E2AtanP4 = N3.frac (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanP4_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP4 = N3.frac (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8e2b7959dac4d74
  have hBridge2 : q11EdgeS003G023082E2AtanP3 = N3.frac (2784792534080600871104320443457658008995027170977220065995752114329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c542bb467a518122
  have hBridge3 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge10 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2784792534080600871104320443457658008995027170977220065995752114329 : Int) * (14069034090892542395209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E2AtanP3 * (q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E2AtanP3 * (q11EdgeS003G023082E2AtanDown ^ 2)) = q11EdgeS003G023082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2AtanDown ^ 2) 3 q11EdgeS003G023082E2AtanP3 q11EdgeS003G023082E2AtanP4 q11EdgeS003G023082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb4bc33e1ece8590 : q11EdgeS003G023082E2AtanP5 = N3.frac (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanP5_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP5 = N3.frac (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb4bc33e1ece8590
  have hBridge2 : q11EdgeS003G023082E2AtanP4 = N3.frac (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8e2b7959dac4d74
  have hBridge3 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge10 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39179341098043005861778820529447090045624527042076771340080329458564424121352631669849761 : Int) * (14069034090892542395209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E2AtanP4 * (q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E2AtanP4 * (q11EdgeS003G023082E2AtanDown ^ 2)) = q11EdgeS003G023082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2AtanDown ^ 2) 4 q11EdgeS003G023082E2AtanP4 q11EdgeS003G023082E2AtanP5 q11EdgeS003G023082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_705a0e07d6dbb284 : q11EdgeS003G023082E2AtanP6 = N3.frac (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanP6_exact : (q11EdgeS003G023082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G023082E2AtanP6 = N3.frac (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_705a0e07d6dbb284
  have hBridge2 : q11EdgeS003G023082E2AtanP5 = N3.frac (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb4bc33e1ece8590
  have hBridge3 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118612959203 : Int) * (118612959203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14069034090892542395209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E2AtanDown ^ 2) = (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanDown) := pow_two q11EdgeS003G023082E2AtanDown
  have hBridge10 : (q11EdgeS003G023082E2AtanDown ^ 2) = N3.frac (14069034090892542395209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (551215485567074304701793770623145054363930773560861776837138131908510827381941405098237725838875744992116195049 : Int) * (14069034090892542395209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E2AtanP5 * (q11EdgeS003G023082E2AtanDown ^ 2)) = N3.frac (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E2AtanP5 * (q11EdgeS003G023082E2AtanDown ^ 2)) = q11EdgeS003G023082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E2AtanDown ^ 2) 5 q11EdgeS003G023082E2AtanP5 q11EdgeS003G023082E2AtanP6 q11EdgeS003G023082E2AtanP5_exact hBridge19
def q11EdgeS003G023082E2AtanSeries : QI := ⟨((16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477 : Rat) / (45045 * 2 ^ 520)), ((16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G023082E2AtanShifted : QI := ⟨((11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G023082E2AtanPositive : QI := ⟨((12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G023082E2AtanValue : QI := ⟨((450707926823 : Rat) / 549755813888), ((56338490853 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_a27be9ab30ee965a : q11EdgeS003G023082E2AtanSeries.lo = N3.frac (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72e3ec5a2c78df3e : q11EdgeS003G023082E2AtanSeries.hi = N3.frac (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanSeries_exact : atser q11EdgeS003G023082E2AtanRatio = q11EdgeS003G023082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082E2AtanRatio q11EdgeS003G023082E2AtanDown q11EdgeS003G023082E2AtanUp q11EdgeS003G023082E2AtanH0 q11EdgeS003G023082E2AtanP6 q11EdgeS003G023082E2AtanSeries
    q11EdgeS003G023082E2AtanDown_exact q11EdgeS003G023082E2AtanUp_exact q11EdgeS003G023082E2AtanH0_exact q11EdgeS003G023082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E2AtanDown = N3.frac (118612959203) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082E2AtanUp = N3.frac (29653239801) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G023082E2AtanH0 = N3.frac (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddb019244879ebdc
  have hBridge7 : q11EdgeS003G023082E2AtanP6 = N3.frac (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_705a0e07d6dbb284
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118612959203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118612959203 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G023082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (118612959203 : Int) * (8913026968927614521673475844758643598301643342381597404434378432529721149025600278305401541089216492591946785270915634173773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1057200504240649889919366349661562954506969941857764973790145620308310902734339809013224038967748564019043335767686117418708609461582919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanH0) = N3.frac (1057200504240649889919366349661562954506969941857764973790145620308310902734339809013224038967748564019043335767686117418708609461582919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118612959203 : Int) * (7755069457871054564176912312591685615371782746942460318709944536096150496129049123033394688130088767333344755628467895960673887120241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) = N3.frac (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) / (13 : Rat)) = N3.frac (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1057200504240649889919366349661562954506969941857764973790145620308310902734339809013224038967748564019043335767686117418708609461582919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanH0) - ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) / (13 : Rat))) = N3.frac (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1057200504240649889919366349661562954506969941857764973790145620308310902734339809013224038967748564019043335767686117418708609461582919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (919851737222890722255303045407945989093095216640465318771589028850365459682703113053542971749771127316478580600893467168978660265380572888527923 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16615000819122837177153853733796695559693058354057250423153749999261417404770180903426165374980914378379836558021290694152757998820101296754491584709140659553867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanH0) + ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) / (13 : Rat))) = N3.frac (16615000819122837177153853733796695559693058354057250423153749999261417404770180903426165374980914378379836558021290694152757998820101296754491584709140659553867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29653239801 : Int) * 1099511627776 - (118612959203 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G023082E2AtanUp - q11EdgeS003G023082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16615000819122837177153853733796695559693058354057250423153749999261417404770180903426165374980914378379836558021290694152757998820101296754491584709140659553867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanH0) + ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G023082E2AtanUp - q11EdgeS003G023082E2AtanDown)) = N3.frac (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G023082E2AtanSeries.lo = N3.frac (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a27be9ab30ee965a
  have hBridge52 : q11EdgeS003G023082E2AtanSeries.hi = N3.frac (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72e3ec5a2c78df3e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanH0) - ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) / (13 : Rat))) = q11EdgeS003G023082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanH0) + ((q11EdgeS003G023082E2AtanDown * q11EdgeS003G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G023082E2AtanUp - q11EdgeS003G023082E2AtanDown)) = q11EdgeS003G023082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_38eac3eec6ac770f : q11EdgeS003G023082E2AtanShifted.lo = N3.frac (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57e489fb499690dc : q11EdgeS003G023082E2AtanShifted.hi = N3.frac (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanShifted_exact : atanS q11EdgeS003G023082E2AtanReduced = q11EdgeS003G023082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082E2AtanReduced q11EdgeS003G023082E2AtanRatio q11EdgeS003G023082E2AtanIndex q11EdgeS003G023082E2AtanSeries q11EdgeS003G023082E2AtanShifted
    q11EdgeS003G023082E2AtanIndex_exact q11EdgeS003G023082E2AtanRatio_exact q11EdgeS003G023082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082E2AtanSeries.lo = N3.frac (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a27be9ab30ee965a
  have hBridge9 : q11EdgeS003G023082E2AtanSeries.hi = N3.frac (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72e3ec5a2c78df3e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16615000819116462604614899101091466309588381288352835273302431574602330292800247870790564242407453325585610644108987497589193807092620274638852497339023161047477 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G023082E2AtanSeries.lo) = N3.frac (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16615000819263456340602837603859279606909091530299696026490093624751868130016505773401301717339233566792331553862185098265121760148426750818965125520762500531787 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G023082E2AtanSeries.hi) = N3.frac (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082E2AtanShifted.lo = N3.frac (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38eac3eec6ac770f
  have hBridge21 : q11EdgeS003G023082E2AtanShifted.hi = N3.frac (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57e489fb499690dc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G023082E2AtanSeries.lo) = q11EdgeS003G023082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G023082E2AtanSeries.hi) = q11EdgeS003G023082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4533b08df7cc2894 : q11EdgeS003G023082E2AtanPositive.lo = N3.frac (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46902ac4a1ff1af0 : q11EdgeS003G023082E2AtanPositive.hi = N3.frac (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E2AtanPositive_exact : atanP q11EdgeS003G023082E2AtanMagnitude = q11EdgeS003G023082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082E2AtanMagnitude q11EdgeS003G023082E2AtanReduced q11EdgeS003G023082E2AtanShifted q11EdgeS003G023082E2AtanPositive
    q11EdgeS003G023082E2AtanReduced_exact q11EdgeS003G023082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E2AtanMagnitude = N3.frac (1800412444656617234369) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (1800412444656617234369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119911871606617234368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082E2AtanShifted.lo = N3.frac (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38eac3eec6ac770f
  have hBridge24 : q11EdgeS003G023082E2AtanShifted.hi = N3.frac (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57e489fb499690dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11072946077651769415926255906184413228576878382161435136655930905110766894934475338339076687340488054206015719431659209390942835597993161455111213071528492711749211186413545051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082E2AtanShifted.hi) = N3.frac (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11072946077637751000843081114078919210534658256706134668981330980384565319340589467799388207794908720934926999180576292092587341172303358922414135496182217611558218969141107109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082E2AtanShifted.lo) = N3.frac (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082E2AtanPositive.lo = N3.frac (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4533b08df7cc2894
  have hBridge46 : q11EdgeS003G023082E2AtanPositive.hi = N3.frac (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46902ac4a1ff1af0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082E2AtanShifted.hi) = q11EdgeS003G023082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082E2AtanShifted.lo) = q11EdgeS003G023082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082E2AtanValue_exact : atanI q11EdgeS003G023082E2AtanArgument = q11EdgeS003G023082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082E2AtanArgument q11EdgeS003G023082E2AtanMagnitude q11EdgeS003G023082E2AtanPositive q11EdgeS003G023082E2AtanValue
    q11EdgeS003G023082E2AtanMagnitude_exact q11EdgeS003G023082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E2AtanArgument = N3.frac (1800412444656617234369) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (1800412444656617234369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1800412444656617234369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082E2AtanPositive.lo = N3.frac (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4533b08df7cc2894
  have hBridge10 : q11EdgeS003G023082E2AtanPositive.hi = N3.frac (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46902ac4a1ff1af0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (901415853646 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7541968227953910494683969891515600032975111819722221728893572906554200943750975797601136995794013461850134532004542704365132242026394459648881219969170616143018649228970819584 rfl
  have hInt13 : (12088426900808727514046712721680985228352554431770491421231851421561850259250226314269529260359399297280661106566193885019286379861738933951992558907086451431735708545732467109 : Int) * 1099511627776 < ((901415853646 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7203019765314260558790443097844320348184752276678763615333913061034833742153880734870553135088021814036034536648051635495886890084546293359837132557173575856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS003G023082E2AtanPositive.lo) = N3.frac (901415853646) 1099511627776 := root129_rdn_cert (901415853646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((901415853648 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8210390702688314289130991417868125315565619196508871787502986332903947595425892550782728822160006751164744752940861256202381652615191472815189381508677191977612876039151681535 rfl
  have hInt17 : (12088426900822745929203612453752820101662146622172591490812250666770056761565249614647162913334502913214108277471686978697072719630691708183994732142987430296970292525636626011 : Int) * 1099511627776 ≤ (901415853648 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6534597290579856764343421571491795065594244899892113556724499634685087090478963981688961308722028524721424315711733083658637479495749280193528971017667000022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS003G023082E2AtanPositive.hi) = N3.frac (901415853648) 1099511627776 := root129_rup_cert (901415853648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082E2AtanValue.lo = N3.frac (450707926823) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G023082E2AtanValue.hi = N3.frac (56338490853) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901415853646 : Int) * 549755813888 = (450707926823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082E2AtanPositive.lo) = q11EdgeS003G023082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (901415853648 : Int) * 68719476736 = (56338490853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082E2AtanPositive.hi) = q11EdgeS003G023082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082E2 : EV := ⟨⟨((-186846902957 : Rat) / 549755813888), ((-46711725739 : Rat) / 137438953472)⟩, ⟨((-802023565253 : Rat) / 1099511627776), ((-200505891313 : Rat) / 274877906944)⟩, ⟨((450707926823 : Rat) / 549755813888), ((56338490853 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G023082E2AtU_exact : edge q11EdgeS003G023082E2U q11EdgeS003G023082Y = q11EdgeS003G023082E2 := by
  refine q11Edge082_exact q11EdgeS003G023082E2U q11EdgeS003G023082Y q11EdgeS003G023082E2LogArgument q11EdgeS003G023082E2AtanArgument q11EdgeS003G023082E2LogValue q11EdgeS003G023082E2AtanValue q11EdgeS003G023082E2
    q11EdgeS003G023082E2LogArgument_exact q11EdgeS003G023082E2AtanArgument_exact q11EdgeS003G023082E2LogValue_exact q11EdgeS003G023082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E2U = N3.frac (1800412444656617234369) (5107705122938974405000) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (5107705122938974405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5107705122938974404999 rfl
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (1800412444656617234369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1800412444656617234369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082E2LogValue.lo = N3.frac (-802023565253) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G023082E2LogValue.hi = N3.frac (-200505891313) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-802023565253 : Int) * (1099511627776 : Int) = (-802023565253 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) = N3.frac (-802023565253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-200505891313 : Int) * (274877906944 : Int) = (-200505891313 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) = N3.frac (-200505891313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082E2AtanValue.lo = N3.frac (450707926823) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G023082E2AtanValue.hi = N3.frac (56338490853) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-802023565253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1901535193029 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1901535193029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1800412444656617234369 : Int) * (-1901535193029 : Int) * (5615981173922445945153551073280000 : Int) = (-3423547625481934432378024548013701 : Int) * 5107705122938974405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3423547625481934432378024548013701) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (450707926823 : Int) * (4387485292126910894651211776 : Int) = (1183460827037857759250234375 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.lo) = N3.frac (1183460827037857759250234375) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3423547625481934432378024548013701 : Int) * 4387485292126910894651211776 + (1183460827037857759250234375 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-1908717766873476500537724548013701 : Int) * 5615981173922445945153551073280000 * 4387485292126910894651211776 := rfl
  have hBridge57 : ((q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.lo)) = N3.frac (-1908717766873476500537724548013701) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-200505891313 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-475383798257 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) - (1 : Rat)) = N3.frac (-475383798257) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1800412444656617234369 : Int) * (-475383798257 : Int) * (1403995293480611486288387768320000 : Int) = (-855886906370033504983341982694833 : Int) * 5107705122938974405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) - (1 : Rat))) = N3.frac (-855886906370033504983341982694833) (1403995293480611486288387768320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (548435661515863861831401472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (56338490853 : Int) * (548435661515863861831401472 : Int) = (147932603380060442674453125 : Int) * 1021541024587794881 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.hi) = N3.frac (147932603380060442674453125) (548435661515863861831401472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (548435661515863861831401472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-855886906370033504983341982694833 : Int) * 548435661515863861831401472 + (147932603380060442674453125 : Int) * 1403995293480611486288387768320000) * (1403995293480611486288387768320000 : Int) = (-477179441717078771736741982694833 : Int) * 1403995293480611486288387768320000 * 548435661515863861831401472 := rfl
  have hBridge77 : ((q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.hi)) = N3.frac (-477179441717078771736741982694833) (1403995293480611486288387768320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-373693805914 : Int) * 5615981173922445945153551073280000 ≤ (-1908717766873476500537724548013701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4424555770049746624524457317761024 rfl
  have hInt80 : (-1908717766873476500537724548013701 : Int) * 1099511627776 < ((-373693805914 : Int)+1) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191425403872699320629093755518975 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.lo))) = N3.frac (-373693805914) 1099511627776 := root129_rdn_cert (-373693805914 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1403995293480611486288387768320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-373693805912 : Int)-1) * 1403995293480611486288387768320000 < (-477179441717078771736741982694833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120902213731319500543835181678591 rfl
  have hInt84 : (-477179441717078771736741982694833 : Int) * 1099511627776 ≤ (-373693805912 : Int) * 1403995293480611486288387768320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283093079749291985744552586641408 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.hi))) = N3.frac (-373693805912) 1099511627776 := root129_rup_cert (-373693805912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082E2.g.lo = N3.frac (-186846902957) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-373693805914 : Int) * 549755813888 = (-186846902957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.lo))) = q11EdgeS003G023082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082E2.g.hi = N3.frac (-46711725739) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-373693805912 : Int) * 137438953472 = (-46711725739 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E2AtanValue.hi))) = q11EdgeS003G023082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082E2.l.lo = N3.frac (-802023565253) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-802023565253 : Int) * 1099511627776 = (-802023565253 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.lo) = q11EdgeS003G023082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082E2.l.hi = N3.frac (-200505891313) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-200505891313 : Int) * 274877906944 = (-200505891313 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E2LogValue.hi) = q11EdgeS003G023082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082E2.a.lo = N3.frac (450707926823) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (450707926823 : Int) * 549755813888 = (450707926823 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G023082E2AtanValue.lo = q11EdgeS003G023082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082E2.a.hi = N3.frac (56338490853) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (56338490853 : Int) * 68719476736 = (56338490853 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G023082E2AtanValue.hi = q11EdgeS003G023082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082E2_exact : edge (q11EdgeS003G023082X - 2) q11EdgeS003G023082Y = q11EdgeS003G023082E2 := by
  rw [q11EdgeS003G023082E2U_exact]
  exact q11EdgeS003G023082E2AtU_exact

end Li2Lean.P0.Q11Data
end
