/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082P01U : Rat := ((20261437450185407 : Rat) / 10100081016402500)
def q11EdgeS003G008082P01LogArgument : Rat := ((415774196128939229666618675755649 : Rat) / 102011636537894157474042006250000)
def q11EdgeS003G008082P01AtanArgument : Rat := ((2894491064312201 : Rat) / 327275350000000)
theorem q11EdgeS003G008082P01U_exact : q11EdgeS003G008082X - pinnedEdge 1 = q11EdgeS003G008082P01U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (12 : Int) * 20200162032805000) * (10100081016402500 : Int) = (20261437450185407 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 1) = N3.frac (20261437450185407) (10100081016402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P01U = N3.frac (20261437450185407) (10100081016402500) := rfl
  have hInt9 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20261437450185407 : Int) * 10100081016402500 = (20261437450185407 : Int) * 10100081016402500 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 1) = q11EdgeS003G008082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P01LogArgument_exact : q11EdgeS003G008082P01U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P01LogArgument := by
  have hBridge1 : q11EdgeS003G008082P01U = N3.frac (20261437450185407) (10100081016402500) := rfl
  have hInt2 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20261437450185407 : Int) * (20261437450185407 : Int) * (102011636537894157474042006250000 : Int) = (410525847547775727166618675755649 : Int) * 10100081016402500 * 10100081016402500 := rfl
  have hBridge6 : (q11EdgeS003G008082P01U * q11EdgeS003G008082P01U) = N3.frac (410525847547775727166618675755649) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01U ^ 2) = (q11EdgeS003G008082P01U * q11EdgeS003G008082P01U) := pow_two q11EdgeS003G008082P01U
  have hBridge8 : (q11EdgeS003G008082P01U ^ 2) = N3.frac (410525847547775727166618675755649) (102011636537894157474042006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((410525847547775727166618675755649 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 102011636537894157474042006250000) * (102011636537894157474042006250000 : Int) = (415774196128939229666618675755649 : Int) * 102011636537894157474042006250000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P01U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (415774196128939229666618675755649) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P01LogArgument = N3.frac (415774196128939229666618675755649) (102011636537894157474042006250000) := rfl
  have hInt23 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (415774196128939229666618675755649 : Int) * 102011636537894157474042006250000 = (415774196128939229666618675755649 : Int) * 102011636537894157474042006250000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P01U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P01AtanArgument_exact : q11EdgeS003G008082P01U / q11EdgeS003G008082Y = q11EdgeS003G008082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P01U = N3.frac (20261437450185407) (10100081016402500) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327275350000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20261437450185407 : Int) * 4040032406561 * (327275350000000 : Int) = (2894491064312201 : Int) * 10100081016402500 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P01U / q11EdgeS003G008082Y) = N3.frac (2894491064312201) (327275350000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P01AtanArgument = N3.frac (2894491064312201) (327275350000000) := rfl
  have hInt10 : (327275350000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (327275350000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2894491064312201 : Int) * 327275350000000 = (2894491064312201 : Int) * 327275350000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P01U / q11EdgeS003G008082Y) = q11EdgeS003G008082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P01LogK : Int := 2
def q11EdgeS003G008082P01LogDown : Rat := ((560167176373 : Rat) / 549755813888)
def q11EdgeS003G008082P01LogUp : Rat := ((1120334352747 : Rat) / 1099511627776)
def q11EdgeS003G008082P01LogY : Rat := ((10411362485 : Rat) / 1109922990261)
theorem q11EdgeS003G008082P01LogK_exact : logRed q11EdgeS003G008082P01LogArgument = q11EdgeS003G008082P01LogK := by
  have hBridge1 : q11EdgeS003G008082P01LogArgument = N3.frac (415774196128939229666618675755649) (102011636537894157474042006250000) := rfl
  have hInt2 : (102011636537894157474042006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-35725006151868581887891601053151 : Int) * 415774196128939229666618675755649 + (145606287856944052690437060306422 : Int) * 102011636537894157474042006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P01LogArgument.num = (415774196128939229666618675755649 : Int) ∧ q11EdgeS003G008082P01LogArgument.den = (102011636537894157474042006250000 : Nat) := N3.canonical hInt2 (-35725006151868581887891601053151) (145606287856944052690437060306422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 415774196128939229666618675755649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (415774196128939229666618675755649 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 415774196128939229666618675755649 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 102011636537894157474042006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102011636537894157474042006250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102011636537894157474042006250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (415774196128939229666618675755649 : Int) * 1 * (408046546151576629896168025000000 : Int) = (415774196128939229666618675755649 : Int) * 102011636537894157474042006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P01LogArgument / pow2z (2 : Int)) = N3.frac (415774196128939229666618675755649) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (415774196128939229666618675755649 : Int) * 3 ≤ (4 : Int) * 408046546151576629896168025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384863596219488830584816072733053 rfl
  have hBridge42 : (q11EdgeS003G008082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt45 : (2 : Int) * 408046546151576629896168025000000 ≤ (415774196128939229666618675755649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431229496083664429207519977266947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 106 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 415774196128939229666618675755649 : Int) - (Nat.log2 102011636537894157474042006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G008082P01LogDown_exact : rdn (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK) = q11EdgeS003G008082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogArgument = N3.frac (415774196128939229666618675755649) (102011636537894157474042006250000) := rfl
  have hInt10 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415774196128939229666618675755649 : Int) * 1 * (408046546151576629896168025000000 : Int) = (415774196128939229666618675755649 : Int) * 102011636537894157474042006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK) = N3.frac (415774196128939229666618675755649) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (408046546151576629896168025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1120334352746 : Int) * 408046546151576629896168025000000 ≤ (415774196128939229666618675755649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20429528784012515939032167306624 rfl
  have hInt18 : (415774196128939229666618675755649 : Int) * 1099511627776 < ((1120334352746 : Int)+1) * 408046546151576629896168025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387617017367564113957135857693375 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK)) = N3.frac (1120334352746) 1099511627776 := root129_rdn_cert (1120334352746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P01LogDown = N3.frac (560167176373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1120334352746 : Int) * 549755813888 = (560167176373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK)) = q11EdgeS003G008082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P01LogUp_exact : rup (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK) = q11EdgeS003G008082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogArgument = N3.frac (415774196128939229666618675755649) (102011636537894157474042006250000) := rfl
  have hInt10 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415774196128939229666618675755649 : Int) * 1 * (408046546151576629896168025000000 : Int) = (415774196128939229666618675755649 : Int) * 102011636537894157474042006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK) = N3.frac (415774196128939229666618675755649) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (408046546151576629896168025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1120334352747 : Int)-1) * 408046546151576629896168025000000 < (415774196128939229666618675755649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20429528784012515939032167306623 rfl
  have hInt18 : (415774196128939229666618675755649 : Int) * 1099511627776 ≤ (1120334352747 : Int) * 408046546151576629896168025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387617017367564113957135857693376 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK)) = N3.frac (1120334352747) 1099511627776 := root129_rup_cert (1120334352747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P01LogUp = N3.frac (1120334352747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1120334352747 : Int) * 1099511627776 = (1120334352747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P01LogArgument / pow2z q11EdgeS003G008082P01LogK)) = q11EdgeS003G008082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P01LogY_exact : logCoordinate q11EdgeS003G008082P01LogDown = q11EdgeS003G008082P01LogY := by
  have hBridge1 : q11EdgeS003G008082P01LogDown = N3.frac (560167176373) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((560167176373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (10411362485 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P01LogDown - (1 : Rat)) = N3.frac (10411362485) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((560167176373 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1109922990261 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P01LogDown + (1 : Rat)) = N3.frac (1109922990261) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10411362485 : Int) * 549755813888 * (1109922990261 : Int) = (10411362485 : Int) * 549755813888 * (1109922990261 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P01LogDown - (1 : Rat)) / (q11EdgeS003G008082P01LogDown + (1 : Rat))) = N3.frac (10411362485) (1109922990261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P01LogDown = ((q11EdgeS003G008082P01LogDown - (1 : Rat)) / (q11EdgeS003G008082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P01LogDown = N3.frac (10411362485) (1109922990261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt23 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10411362485 : Int) * 1109922990261 = (10411362485 : Int) * 1109922990261 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P01LogDown = q11EdgeS003G008082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P01LogH0 : Rat := ((72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684 : Rat) / 72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759)
def q11EdgeS003G008082P01LogH1 : Rat := ((19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173 : Rat) / 59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279)
def q11EdgeS003G008082P01LogH2 : Rat := ((47990342540687619507444991190198279558970459097852525071613974600258421024 : Rat) / 239936631788688493911294523369337901158473752620835854286975423068227696995)
def q11EdgeS003G008082P01LogH3 : Rat := ((5565094478586665775086018298719113967053846883117 : Rat) / 38952995368835049821109850813455166894534470253119)
def q11EdgeS003G008082P01LogH4 : Rat := ((501933150208454277692828 : Rat) / 4517073162469706303109777)
def q11EdgeS003G008082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P01LogP1 : Rat := ((108396468794065375225 : Rat) / 1231929044309919900848121)
def q11EdgeS003G008082P01LogP2 : Rat := ((11749794447022788701509230731220043800625 : Rat) / 1517649170214352590432851330394357151735109230641)
def q11EdgeS003G008082P01LogP3 : Rat := ((1273636227113388347145678975051127903180391395084225714515625 : Rat) / 1869636091859910342165931350929905723312782487954565098340068231700475561)
def q11EdgeS003G008082P01LogP4 : Rat := ((138057669547287560925895518854778517182367686083127593968186993287943494750390625 : Rat) / 2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881)
def q11EdgeS003G008082P01LogP5 : Rat := ((14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625 : Rat) / 2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601)
def q11EdgeS003G008082P01LogP6 : Rat := ((1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625 : Rat) / 3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721)
theorem q11EdgeS003G008082P01LogH6_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 6 0 = q11EdgeS003G008082P01LogH6 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P01LogH5_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 5 1 = q11EdgeS003G008082P01LogH5 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108396468794065375225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1231929044309919900848121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH6)) = q11EdgeS003G008082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 5 0 q11EdgeS003G008082P01LogH6 q11EdgeS003G008082P01LogH5 q11EdgeS003G008082P01LogH6_exact hBridge32
theorem q11EdgeS003G008082P01LogH4_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 4 2 = q11EdgeS003G008082P01LogH4 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH4 = N3.frac (501933150208454277692828) (4517073162469706303109777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13551219487409118909329331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108396468794065375225 : Int) * (1 : Int) * (13551219487409118909329331 : Int) = (108396468794065375225 : Int) * 1231929044309919900848121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH5) = N3.frac (108396468794065375225) (13551219487409118909329331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13551219487409118909329331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4517073162469706303109777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13551219487409118909329331 + (108396468794065375225 : Int) * 9) * (4517073162469706303109777 : Int) = (501933150208454277692828 : Int) * 9 * 13551219487409118909329331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH5)) = N3.frac (501933150208454277692828) (4517073162469706303109777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4517073162469706303109777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4517073162469706303109777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501933150208454277692828 : Int) * 4517073162469706303109777 = (501933150208454277692828 : Int) * 4517073162469706303109777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH5)) = q11EdgeS003G008082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 4 1 q11EdgeS003G008082P01LogH5 q11EdgeS003G008082P01LogH4 q11EdgeS003G008082P01LogH5_exact hBridge32
theorem q11EdgeS003G008082P01LogH3_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 3 3 = q11EdgeS003G008082P01LogH3 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH3 = N3.frac (5565094478586665775086018298719113967053846883117) (38952995368835049821109850813455166894534470253119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P01LogH4 = N3.frac (501933150208454277692828) (4517073162469706303109777) := rfl
  have hInt19 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4517073162469706303109777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5564713624119292831587121544779309556362067179017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108396468794065375225 : Int) * (501933150208454277692828 : Int) * (5564713624119292831587121544779309556362067179017 : Int) = (54407781053277642699536277114915813111386300 : Int) * 1231929044309919900848121 * 4517073162469706303109777 := rfl
  have hBridge23 : ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH4) = N3.frac (54407781053277642699536277114915813111386300) (5564713624119292831587121544779309556362067179017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5564713624119292831587121544779309556362067179017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38952995368835049821109850813455166894534470253119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5564713624119292831587121544779309556362067179017 + (54407781053277642699536277114915813111386300 : Int) * 7) * (38952995368835049821109850813455166894534470253119 : Int) = (5565094478586665775086018298719113967053846883117 : Int) * 7 * 5564713624119292831587121544779309556362067179017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH4)) = N3.frac (5565094478586665775086018298719113967053846883117) (38952995368835049821109850813455166894534470253119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38952995368835049821109850813455166894534470253119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38952995368835049821109850813455166894534470253119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5565094478586665775086018298719113967053846883117 : Int) * 38952995368835049821109850813455166894534470253119 = (5565094478586665775086018298719113967053846883117 : Int) * 38952995368835049821109850813455166894534470253119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH4)) = q11EdgeS003G008082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 3 2 q11EdgeS003G008082P01LogH4 q11EdgeS003G008082P01LogH3 q11EdgeS003G008082P01LogH4_exact hBridge32
theorem q11EdgeS003G008082P01LogH2_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 2 4 = q11EdgeS003G008082P01LogH2 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH2 = N3.frac (47990342540687619507444991190198279558970459097852525071613974600258421024) (239936631788688493911294523369337901158473752620835854286975423068227696995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P01LogH3 = N3.frac (5565094478586665775086018298719113967053846883117) (38952995368835049821109850813455166894534470253119) := rfl
  have hInt19 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38952995368835049821109850813455166894534470253119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47987326357737698782258904673867580231694750524167170857395084613645539399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108396468794065375225 : Int) * (5565094478586665775086018298719113967053846883117 : Int) * (47987326357737698782258904673867580231694750524167170857395084613645539399 : Int) = (603236589984145037217303266139865455141714737070842843777997322576325 : Int) * 1231929044309919900848121 * 38952995368835049821109850813455166894534470253119 := rfl
  have hBridge23 : ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH3) = N3.frac (603236589984145037217303266139865455141714737070842843777997322576325) (47987326357737698782258904673867580231694750524167170857395084613645539399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47987326357737698782258904673867580231694750524167170857395084613645539399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239936631788688493911294523369337901158473752620835854286975423068227696995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47987326357737698782258904673867580231694750524167170857395084613645539399 + (603236589984145037217303266139865455141714737070842843777997322576325 : Int) * 5) * (239936631788688493911294523369337901158473752620835854286975423068227696995 : Int) = (47990342540687619507444991190198279558970459097852525071613974600258421024 : Int) * 5 * 47987326357737698782258904673867580231694750524167170857395084613645539399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH3)) = N3.frac (47990342540687619507444991190198279558970459097852525071613974600258421024) (239936631788688493911294523369337901158473752620835854286975423068227696995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239936631788688493911294523369337901158473752620835854286975423068227696995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239936631788688493911294523369337901158473752620835854286975423068227696995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47990342540687619507444991190198279558970459097852525071613974600258421024 : Int) * 239936631788688493911294523369337901158473752620835854286975423068227696995 = (47990342540687619507444991190198279558970459097852525071613974600258421024 : Int) * 239936631788688493911294523369337901158473752620835854286975423068227696995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH3)) = q11EdgeS003G008082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 2 3 q11EdgeS003G008082P01LogH3 q11EdgeS003G008082P01LogH2 q11EdgeS003G008082P01LogH3_exact hBridge32
theorem q11EdgeS003G008082P01LogH1_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 1 5 = q11EdgeS003G008082P01LogH1 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH1 = N3.frac (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173) (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P01LogH2 = N3.frac (47990342540687619507444991190198279558970459097852525071613974600258421024) (239936631788688493911294523369337901158473752620835854286975423068227696995) := rfl
  have hInt19 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239936631788688493911294523369337901158473752620835854286975423068227696995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108396468794065375225 : Int) * (47990342540687619507444991190198279558970459097852525071613974600258421024 : Int) * (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) = (1040396733525630720536466232599989266872122336537801044174236443762919092713273140877717746080 : Int) * 1231929044309919900848121 * 239936631788688493911294523369337901158473752620835854286975423068227696995 := rfl
  have hBridge23 : ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH2) = N3.frac (1040396733525630720536466232599989266872122336537801044174236443762919092713273140877717746080) (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 + (1040396733525630720536466232599989266872122336537801044174236443762919092713273140877717746080 : Int) * 3) * (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) = (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173 : Int) * 3 * 59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH2)) = N3.frac (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173) (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173 : Int) * 59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 = (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173 : Int) * 59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH2)) = q11EdgeS003G008082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 1 4 q11EdgeS003G008082P01LogH2 q11EdgeS003G008082P01LogH1 q11EdgeS003G008082P01LogH2_exact hBridge32
theorem q11EdgeS003G008082P01LogH0_exact : hsum (q11EdgeS003G008082P01LogY ^ 2) 0 6 = q11EdgeS003G008082P01LogH0 := by
  have hBridge1 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt2 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge6 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge8 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P01LogH0 = N3.frac (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684) (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P01LogH1 = N3.frac (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173) (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279) := rfl
  have hInt19 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108396468794065375225 : Int) * (19706700763025536527502092348247092068256135483206478340109310104144243820883295046338813924619173 : Int) * (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) = (2136136774293281889224878142127703263953208539903985100667140858495682688077756620378605132643350639815142473474188925 : Int) * 1231929044309919900848121 * 59116981098876032690344667646043476236967790082609821617195407603101442705371745319593808620619279 := rfl
  have hBridge23 : ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH1) = N3.frac (2136136774293281889224878142127703263953208539903985100667140858495682688077756620378605132643350639815142473474188925) (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 + (2136136774293281889224878142127703263953208539903985100667140858495682688077756620378605132643350639815142473474188925 : Int) * 1) * (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) = (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684 : Int) * 1 * 72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH1)) = N3.frac (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684) (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684 : Int) * 72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 = (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684 : Int) * 72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P01LogY ^ 2) * q11EdgeS003G008082P01LogH1)) = q11EdgeS003G008082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 0 5 q11EdgeS003G008082P01LogH1 q11EdgeS003G008082P01LogH0 q11EdgeS003G008082P01LogH1_exact hBridge32
theorem q11EdgeS003G008082P01LogP0_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P01LogP0 := by
  have hBridge1 : q11EdgeS003G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P01LogP1_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P01LogP1 := by
  have hBridge1 : q11EdgeS003G008082P01LogP1 = N3.frac (108396468794065375225) (1231929044309919900848121) := rfl
  have hBridge2 : q11EdgeS003G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt4 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge8 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge10 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108396468794065375225 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1 * 1231929044309919900848121 := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogP0 * (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108396468794065375225 : Int) * 1231929044309919900848121 = (108396468794065375225 : Int) * 1231929044309919900848121 := rfl
  have hBridge19 : (q11EdgeS003G008082P01LogP0 * (q11EdgeS003G008082P01LogY ^ 2)) = q11EdgeS003G008082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 0 q11EdgeS003G008082P01LogP0 q11EdgeS003G008082P01LogP1 q11EdgeS003G008082P01LogP0_exact hBridge19
theorem q11EdgeS003G008082P01LogP2_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P01LogP2 := by
  have hBridge1 : q11EdgeS003G008082P01LogP2 = N3.frac (11749794447022788701509230731220043800625) (1517649170214352590432851330394357151735109230641) := rfl
  have hBridge2 : q11EdgeS003G008082P01LogP1 = N3.frac (108396468794065375225) (1231929044309919900848121) := rfl
  have hBridge3 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt4 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge8 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge10 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge9.trans hBridge8
  have hInt11 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1517649170214352590432851330394357151735109230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108396468794065375225 : Int) * (108396468794065375225 : Int) * (1517649170214352590432851330394357151735109230641 : Int) = (11749794447022788701509230731220043800625 : Int) * 1231929044309919900848121 * 1231929044309919900848121 := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogP1 * (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (11749794447022788701509230731220043800625) (1517649170214352590432851330394357151735109230641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1517649170214352590432851330394357151735109230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1517649170214352590432851330394357151735109230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11749794447022788701509230731220043800625 : Int) * 1517649170214352590432851330394357151735109230641 = (11749794447022788701509230731220043800625 : Int) * 1517649170214352590432851330394357151735109230641 := rfl
  have hBridge19 : (q11EdgeS003G008082P01LogP1 * (q11EdgeS003G008082P01LogY ^ 2)) = q11EdgeS003G008082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 1 q11EdgeS003G008082P01LogP1 q11EdgeS003G008082P01LogP2 q11EdgeS003G008082P01LogP1_exact hBridge19
theorem q11EdgeS003G008082P01LogP3_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P01LogP3 := by
  have hBridge1 : q11EdgeS003G008082P01LogP3 = N3.frac (1273636227113388347145678975051127903180391395084225714515625) (1869636091859910342165931350929905723312782487954565098340068231700475561) := rfl
  have hBridge2 : q11EdgeS003G008082P01LogP2 = N3.frac (11749794447022788701509230731220043800625) (1517649170214352590432851330394357151735109230641) := rfl
  have hBridge3 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt4 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge8 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge10 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge9.trans hBridge8
  have hInt11 : (1517649170214352590432851330394357151735109230641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1869636091859910342165931350929905723312782487954565098340068231700475561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11749794447022788701509230731220043800625 : Int) * (108396468794065375225 : Int) * (1869636091859910342165931350929905723312782487954565098340068231700475561 : Int) = (1273636227113388347145678975051127903180391395084225714515625 : Int) * 1517649170214352590432851330394357151735109230641 * 1231929044309919900848121 := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogP2 * (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (1273636227113388347145678975051127903180391395084225714515625) (1869636091859910342165931350929905723312782487954565098340068231700475561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1869636091859910342165931350929905723312782487954565098340068231700475561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1869636091859910342165931350929905723312782487954565098340068231700475561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1273636227113388347145678975051127903180391395084225714515625 : Int) * 1869636091859910342165931350929905723312782487954565098340068231700475561 = (1273636227113388347145678975051127903180391395084225714515625 : Int) * 1869636091859910342165931350929905723312782487954565098340068231700475561 := rfl
  have hBridge19 : (q11EdgeS003G008082P01LogP2 * (q11EdgeS003G008082P01LogY ^ 2)) = q11EdgeS003G008082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 2 q11EdgeS003G008082P01LogP2 q11EdgeS003G008082P01LogP3 q11EdgeS003G008082P01LogP2_exact hBridge19
theorem q11EdgeS003G008082P01LogP4_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P01LogP4 := by
  have hBridge1 : q11EdgeS003G008082P01LogP4 = N3.frac (138057669547287560925895518854778517182367686083127593968186993287943494750390625) (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881) := rfl
  have hBridge2 : q11EdgeS003G008082P01LogP3 = N3.frac (1273636227113388347145678975051127903180391395084225714515625) (1869636091859910342165931350929905723312782487954565098340068231700475561) := rfl
  have hBridge3 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt4 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge8 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge10 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge9.trans hBridge8
  have hInt11 : (1869636091859910342165931350929905723312782487954565098340068231700475561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1273636227113388347145678975051127903180391395084225714515625 : Int) * (108396468794065375225 : Int) * (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 : Int) = (138057669547287560925895518854778517182367686083127593968186993287943494750390625 : Int) * 1869636091859910342165931350929905723312782487954565098340068231700475561 * 1231929044309919900848121 := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogP3 * (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (138057669547287560925895518854778517182367686083127593968186993287943494750390625) (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138057669547287560925895518854778517182367686083127593968186993287943494750390625 : Int) * 2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 = (138057669547287560925895518854778517182367686083127593968186993287943494750390625 : Int) * 2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 := rfl
  have hBridge19 : (q11EdgeS003G008082P01LogP3 * (q11EdgeS003G008082P01LogY ^ 2)) = q11EdgeS003G008082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 3 q11EdgeS003G008082P01LogP3 q11EdgeS003G008082P01LogP4 q11EdgeS003G008082P01LogP3_exact hBridge19
theorem q11EdgeS003G008082P01LogP5_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P01LogP5 := by
  have hBridge1 : q11EdgeS003G008082P01LogP5 = N3.frac (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625) (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601) := rfl
  have hBridge2 : q11EdgeS003G008082P01LogP4 = N3.frac (138057669547287560925895518854778517182367686083127593968186993287943494750390625) (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881) := rfl
  have hBridge3 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt4 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge8 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge10 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge9.trans hBridge8
  have hInt11 : (2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138057669547287560925895518854778517182367686083127593968186993287943494750390625 : Int) * (108396468794065375225 : Int) * (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 : Int) = (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625 : Int) * 2303259003852312961961480557638057515726017795426356686384236659861095170339158908555602933270881 * 1231929044309919900848121 := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogP4 * (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625) (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625 : Int) * 2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 = (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625 : Int) * 2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 := rfl
  have hBridge19 : (q11EdgeS003G008082P01LogP4 * (q11EdgeS003G008082P01LogY ^ 2)) = q11EdgeS003G008082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 4 q11EdgeS003G008082P01LogP4 q11EdgeS003G008082P01LogP5 q11EdgeS003G008082P01LogP4_exact hBridge19
theorem q11EdgeS003G008082P01LogP6_exact : (q11EdgeS003G008082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P01LogP6 := by
  have hBridge1 : q11EdgeS003G008082P01LogP6 = N3.frac (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625) (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721) := rfl
  have hBridge2 : q11EdgeS003G008082P01LogP5 = N3.frac (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625) (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601) := rfl
  have hBridge3 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hInt4 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge8 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge10 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge9.trans hBridge8
  have hInt11 : (2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14964963868863945756457836928481669783411734579429691983003297881852633352674292997879249355947265625 : Int) * (108396468794065375225 : Int) * (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 : Int) = (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625 : Int) * 2837451663413998026519465885741672473252231942139182005912163345335763192402306999261034334414871621569868627800532864601 * 1231929044309919900848121 := rfl
  have hBridge15 : (q11EdgeS003G008082P01LogP5 * (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625) (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625 : Int) * 3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 = (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625 : Int) * 3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 := rfl
  have hBridge19 : (q11EdgeS003G008082P01LogP5 * (q11EdgeS003G008082P01LogY ^ 2)) = q11EdgeS003G008082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01LogY ^ 2) 5 q11EdgeS003G008082P01LogP5 q11EdgeS003G008082P01LogP6 q11EdgeS003G008082P01LogP5_exact hBridge19
def q11EdgeS003G008082P01LogPositive : QI := ⟨((1544874777065 : Rat) / 1099511627776), ((1544874777067 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P01LogPositive_exact : logPos q11EdgeS003G008082P01LogArgument q11EdgeS003G008082P01LogK = q11EdgeS003G008082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P01LogArgument q11EdgeS003G008082P01LogK q11EdgeS003G008082P01LogDown q11EdgeS003G008082P01LogUp q11EdgeS003G008082P01LogY q11EdgeS003G008082P01LogH0 q11EdgeS003G008082P01LogP6 q11EdgeS003G008082P01LogPositive
    q11EdgeS003G008082P01LogDown_exact q11EdgeS003G008082P01LogUp_exact q11EdgeS003G008082P01LogY_exact q11EdgeS003G008082P01LogH0_exact q11EdgeS003G008082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01LogDown = N3.frac (560167176373) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082P01LogUp = N3.frac (1120334352747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082P01LogY = N3.frac (10411362485) (1109922990261) := rfl
  have hBridge7 : q11EdgeS003G008082P01LogH0 = N3.frac (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684) (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759) := rfl
  have hBridge8 : q11EdgeS003G008082P01LogP6 = N3.frac (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625) (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (560167176373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560167176372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1109922990261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1109922990260 rfl
  have hInt15 : (0 : Int) * 1109922990261 ≤ (10411362485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10411362485 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G008082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10411362485 : Int) * (72830062164400242629222182612178387850071239723445575470179526337809750954347290737653593188447681637599776589353817713684 : Int) * (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) = (758260176998654588634781596778253371390011509834123039389463356728541878153284330447394597047655727986929679426779588135778068744740 : Int) * 1109922990261 * 72827926027625949347332957734036260146807286514905671485078859196951255271659212981033214583315038286959961446880343524759 := rfl
  have hBridge21 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0) = N3.frac (758260176998654588634781596778253371390011509834123039389463356728541878153284330447394597047655727986929679426779588135778068744740) (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (758260176998654588634781596778253371390011509834123039389463356728541878153284330447394597047655727986929679426779588135778068744740 : Int) * (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) = (1516520353997309177269563193556506742780023019668246078778926713457083756306568660894789194095311455973859358853559176271556137489480 : Int) * 1 * 80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) = N3.frac (1516520353997309177269563193556506742780023019668246078778926713457083756306568660894789194095311455973859358853559176271556137489480) (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3879779228188584693657420531466191402452264549662439143031814633823123728037446807966260957411609015132634717940575035620086419746907001477659099862542882181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10411362485 : Int) * (1622149239015626542301634495543120354770815624263027564768419453734394806894650736712904347248534657079417563828369140625 : Int) * (3879779228188584693657420531466191402452264549662439143031814633823123728037446807966260957411609015132634717940575035620086419746907001477659099862542882181 : Int) = (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * 1109922990261 * 3495539115985199103214614525217805436546924152569983201457111018344450863432917208616671293530605945481989310059949137277028287266671193558264721 := rfl
  have hBridge31 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) = N3.frac (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125) (3879779228188584693657420531466191402452264549662439143031814633823123728037446807966260957411609015132634717940575035620086419746907001477659099862542882181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1109922990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10411362485 : Int) * (10411362485 : Int) * (1231929044309919900848121 : Int) = (108396468794065375225 : Int) * 1109922990261 * 1109922990261 := rfl
  have hBridge36 : (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) = N3.frac (108396468794065375225) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G008082P01LogY ^ 2) = (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogY) := pow_two q11EdgeS003G008082P01LogY
  have hBridge38 : (q11EdgeS003G008082P01LogY ^ 2) = N3.frac (108396468794065375225) (1231929044309919900848121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1231929044309919900848121 - (108396468794065375225 : Int) * 1) * (1231929044309919900848121 : Int) = (1231820647841125835472896 : Int) * 1 * 1231929044309919900848121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2)) = N3.frac (1231820647841125835472896) (1231929044309919900848121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3879779228188584693657420531466191402452264549662439143031814633823123728037446807966260957411609015132634717940575035620086419746907001477659099862542882181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1231929044309919900848121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3879437849462286552328489351569553244273667728896872887540904773974485097813175875146873021764693534605077599309981917509137239789967503301808900043708563456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1231820647841125835472896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * 1231929044309919900848121 * (3879437849462286552328489351569553244273667728896872887540904773974485097813175875146873021764693534605077599309981917509137239789967503301808900043708563456 : Int) = (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * 3879779228188584693657420531466191402452264549662439143031814633823123728037446807966260957411609015132634717940575035620086419746907001477659099862542882181 * (1231820647841125835472896 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))) = N3.frac (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125) (3879437849462286552328489351569553244273667728896872887540904773974485097813175875146873021764693534605077599309981917509137239789967503301808900043708563456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3879437849462286552328489351569553244273667728896872887540904773974485097813175875146873021764693534605077599309981917509137239789967503301808900043708563456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * (1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 : Int) = (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * 1 * 3879437849462286552328489351569553244273667728896872887540904773974485097813175875146873021764693534605077599309981917509137239789967503301808900043708563456 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2)))) = N3.frac (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125) (1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G008082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G008082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G008082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G008082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1120334352747 : Int) * 549755813888 - (560167176373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G008082P01LogUp - q11EdgeS003G008082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1120334352746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (560167176373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1120334352746 : Int) = (1 : Int) * 1099511627776 * (560167176373 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G008082P01LogUp - q11EdgeS003G008082P01LogDown) / q11EdgeS003G008082P01LogDown) = N3.frac (1) (1120334352746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3048129738863225148258098776233220406215024644133257268782139465265666862567495330472543088529402062903989542314985792328607831263545895451421278605771014144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1516520353997309177269563193556506742780023019668246078778926713457083756306568660894789194095311455973859358853559176271556137489480 : Int) * 1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 - (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * 80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099) * (3048129738863225148258098776233220406215024644133257268782139465265666862567495330472543088529402062903989542314985792328607831263545895451421278605771014144 : Int) = (57186155660976088064414352194220408105192418313843567277699238438918826931277951382021498960363784975330005914110760463796434663433113311686155375190302255 : Int) * 80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 * 1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) = N3.frac (57186155660976088064414352194220408105192418313843567277699238438918826931277951382021498960363784975330005914110760463796434663433113311686155375190302255) (3048129738863225148258098776233220406215024644133257268782139465265666862567495330472543088529402062903989542314985792328607831263545895451421278605771014144) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G008082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3048129738863225148258098776233220406215024644133257268782139465265666862567495330472543088529402062903989542314985792328607831263545895451421278605771014144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1453461522513973783616113079182253077609550783220890650168485386498292380603549638019820732369137793972010394246571441807083049423001239515028609564672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((57186155660976088064414352194220408105192418313843567277699238438918826931277951382021498960363784975330005914110760463796434663433113311686155375190302255 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3048129738863225148258098776233220406215024644133257268782139465265666862567495330472543088529402062903989542314985792328607831263545895451421278605771014144) * (1453461522513973783616113079182253077609550783220890650168485386498292380603549638019820732369137793972010394246571441807083049423001239515028609564672000000000000000000000 : Int) = (2042193996719794188521688719261679428837828312855551727202576331218093650546242407930776449767091835026940180375052428970179846629486511141096207090669710205535818859779323 : Int) * 3048129738863225148258098776233220406215024644133257268782139465265666862567495330472543088529402062903989542314985792328607831263545895451421278605771014144 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogK : Rat) * L2.lo)) = N3.frac (2042193996719794188521688719261679428837828312855551727202576331218093650546242407930776449767091835026940180375052428970179846629486511141096207090669710205535818859779323) (1453461522513973783616113079182253077609550783220890650168485386498292380603549638019820732369137793972010394246571441807083049423001239515028609564672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1516520353997309177269563193556506742780023019668246078778926713457083756306568660894789194095311455973859358853559176271556137489480 : Int) * 1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 + (16888783732158592511289502941079542961500760563303940960350830013354471246681786027390344536336806699938987689692775449434814453125 : Int) * 80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099) * (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 : Int) = (400303089626832616450900836912784964225382176565969674693839822089164181205646787392410786520913921826602643986355122656322441301760966422862975192250084535 : Int) * 80833389431089504994390717753359052599145646300727484243066848043274718385777533558858253407674300413672303412302706994863417969372099 * 1939718924731143276164244675784776622136833864448436443770452386987242548906587937573436510882346767302538799654990958754568619894983751650904450021854281728 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) = N3.frac (400303089626832616450900836912784964225382176565969674693839822089164181205646787392410786520913921826602643986355122656322441301760966422862975192250084535) (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1120334352746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((400303089626832616450900836912784964225382176565969674693839822089164181205646787392410786520913921826602643986355122656322441301760966422862975192250084535 : Int) * 1120334352746 + (1 : Int) * 21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008) * (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 : Int) = (400303089645877741792049808959399097045312346626342210377629056877680428634455921557102411746066215649814987338843450761474221722983850271927124853134617783 : Int) * 21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 * 1120334352746 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogUp - q11EdgeS003G008082P01LogDown) / q11EdgeS003G008082P01LogDown)) = N3.frac (400303089645877741792049808959399097045312346626342210377629056877680428634455921557102411746066215649814987338843450761474221722983850271927124853134617783) (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G008082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10174230657597816485312791554275771543266855482546234551179397705488046664224847466138745126583964557804072759726000092649581345961008676605200266952704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((400303089645877741792049808959399097045312346626342210377629056877680428634455921557102411746066215649814987338843450761474221722983850271927124853134617783 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008) * (10174230657597816485312791554275771543266855482546234551179397705488046664224847466138745126583964557804072759726000092649581345961008676605200266952704000000000000000000000 : Int) = (14295357977047640743117465470687593534091636683954345910913994903559649939485041485945976785360888427506467877033611973301529537535862030444493244701756140333671032454704419 : Int) * 21336908172042576037806691433632542843505172508932800881474976256859668037972467313307801619705814440327926796204900546300254818844821268159948950240397099008 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogUp - q11EdgeS003G008082P01LogDown) / q11EdgeS003G008082P01LogDown)) + ((q11EdgeS003G008082P01LogK : Rat) * L2.hi)) = N3.frac (14295357977047640743117465470687593534091636683954345910913994903559649939485041485945976785360888427506467877033611973301529537535862030444493244701756140333671032454704419) (10174230657597816485312791554275771543266855482546234551179397705488046664224847466138745126583964557804072759726000092649581345961008676605200266952704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1453461522513973783616113079182253077609550783220890650168485386498292380603549638019820732369137793972010394246571441807083049423001239515028609564672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1544874777065 : Int) * 1453461522513973783616113079182253077609550783220890650168485386498292380603549638019820732369137793972010394246571441807083049423001239515028609564672000000000000000000000 ≤ (2042193996719794188521688719261679428837828312855551727202576331218093650546242407930776449767091835026940180375052428970179846629486511141096207090669710205535818859779323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1425385469989736052271917924509654849457880505291234683236472087612224320717824240944660859374391875218131556032015815757324244783357948962263590219207720789043727877275648 rfl
  have hInt114 : (2042193996719794188521688719261679428837828312855551727202576331218093650546242407930776449767091835026940180375052428970179846629486511141096207090669710205535818859779323 : Int) * 1099511627776 < ((1544874777065 : Int)+1) * 1453461522513973783616113079182253077609550783220890650168485386498292380603549638019820732369137793972010394246571441807083049423001239515028609564672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28076052524237731344195154672598228151670277929655966932013298886068059885725397075159872994745918753878838214555626049758804639643290552765019345464279210956272122724351 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogK : Rat) * L2.lo))) = N3.frac (1544874777065) 1099511627776 := root129_rdn_cert (1544874777065 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10174230657597816485312791554275771543266855482546234551179397705488046664224847466138745126583964557804072759726000092649581345961008676605200266952704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1544874777067 : Int)-1) * 10174230657597816485312791554275771543266855482546234551179397705488046664224847466138745126583964557804072759726000092649581345961008676605200266952704000000000000000000000 < (14295357977047640743117465470687593534091636683954345910913994903559649939485041485945976785360888427506467877033611973301529537535862030444493244701756140333671032454704419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9788598329564212761279778647817862977183776687397422713840826553771672466401901214062006165145293056933930653610867586854654270426784192621502338191260675970580723630342143 rfl
  have hInt118 : (14295357977047640743117465470687593534091636683954345910913994903559649939485041485945976785360888427506467877033611973301529537535862030444493244701756140333671032454704419 : Int) * 1099511627776 ≤ (1544874777067 : Int) * 10174230657597816485312791554275771543266855482546234551179397705488046664224847466138745126583964557804072759726000092649581345961008676605200266952704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385632328033603724033012906457908566083078795148811837338571151716374197822946252076738961438671500870142106115132505794927075534224483983697928761443324029419276369657856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogUp - q11EdgeS003G008082P01LogDown) / q11EdgeS003G008082P01LogDown)) + ((q11EdgeS003G008082P01LogK : Rat) * L2.hi))) = N3.frac (1544874777067) 1099511627776 := root129_rup_cert (1544874777067 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G008082P01LogPositive.lo = N3.frac (1544874777065) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G008082P01LogPositive.hi = N3.frac (1544874777067) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1544874777065 : Int) * 1099511627776 = (1544874777065 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogK : Rat) * L2.lo))) = q11EdgeS003G008082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1544874777067 : Int) * 1099511627776 = (1544874777067 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P01LogY * q11EdgeS003G008082P01LogP6) / ((1 : Rat) - (q11EdgeS003G008082P01LogY ^ 2))))) + ((q11EdgeS003G008082P01LogUp - q11EdgeS003G008082P01LogDown) / q11EdgeS003G008082P01LogDown)) + ((q11EdgeS003G008082P01LogK : Rat) * L2.hi))) = q11EdgeS003G008082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G008082P01LogValue : QI := ⟨((1544874777065 : Rat) / 1099511627776), ((1544874777067 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082P01LogValue_exact : logI q11EdgeS003G008082P01LogArgument = q11EdgeS003G008082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P01LogArgument q11EdgeS003G008082P01LogK q11EdgeS003G008082P01LogPositive q11EdgeS003G008082P01LogValue q11EdgeS003G008082P01LogK_exact q11EdgeS003G008082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01LogArgument = N3.frac (415774196128939229666618675755649) (102011636537894157474042006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102011636537894157474042006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102011636537894157474042006249999 rfl
  have hInt7 : (0 : Int) * 102011636537894157474042006250000 < (415774196128939229666618675755649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415774196128939229666618675755648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P01LogPositive.lo = N3.frac (1544874777065) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082P01LogPositive.hi = N3.frac (1544874777067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082P01LogValue.lo = N3.frac (1544874777065) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082P01LogValue.hi = N3.frac (1544874777067) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1544874777065 : Int) * 1099511627776 = (1544874777065 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082P01LogPositive.lo = q11EdgeS003G008082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1544874777067 : Int) * 1099511627776 = (1544874777067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082P01LogPositive.hi = q11EdgeS003G008082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P01AtanMagnitude : Rat := ((2894491064312201 : Rat) / 327275350000000)
def q11EdgeS003G008082P01AtanReduced : Rat := ((327275350000000 : Rat) / 2894491064312201)
def q11EdgeS003G008082P01AtanRatio : Rat := ((327275350000000 : Rat) / 2894491064312201)
def q11EdgeS003G008082P01AtanDown : Rat := ((124319973637 : Rat) / 1099511627776)
def q11EdgeS003G008082P01AtanUp : Rat := ((62159986819 : Rat) / 549755813888)
def q11EdgeS003G008082P01AtanIndex : Nat := 0
theorem q11EdgeS003G008082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P01AtanArgument = q11EdgeS003G008082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P01AtanArgument = N3.frac (2894491064312201) (327275350000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (327275350000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327275349999999 rfl
  have hInt5 : (0 : Int) * 327275350000000 ≤ (2894491064312201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2894491064312201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P01AtanMagnitude = N3.frac (2894491064312201) (327275350000000) := rfl
  have hInt8 : (327275350000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (327275350000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2894491064312201 : Int) * 327275350000000 = (2894491064312201 : Int) * 327275350000000 := rfl
  have hBridge11 : q11EdgeS003G008082P01AtanArgument = q11EdgeS003G008082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P01AtanMagnitude = q11EdgeS003G008082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P01AtanMagnitude = N3.frac (2894491064312201) (327275350000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (327275350000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327275349999999 rfl
  have hInt5 : (1 : Int) * 327275350000000 < (2894491064312201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2567215714312200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (327275350000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 327275350000000 * (2894491064312201 : Int) = (327275350000000 : Int) * 1 * (2894491064312201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P01AtanMagnitude) = N3.frac (327275350000000) (2894491064312201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P01AtanReduced = N3.frac (327275350000000) (2894491064312201) := rfl
  have hInt14 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (327275350000000 : Int) * 2894491064312201 = (327275350000000 : Int) * 2894491064312201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P01AtanMagnitude) = q11EdgeS003G008082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P01AtanIndex_exact : atIdx q11EdgeS003G008082P01AtanReduced = q11EdgeS003G008082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P01AtanReduced = N3.frac (327275350000000) (2894491064312201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2894491064312201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2894491064312200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (327275350000000 : Int) * 8 < (1 : Int) * 2894491064312201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276288264312200 rfl
  have hBridge13 : q11EdgeS003G008082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G008082P01AtanIndex]
theorem q11EdgeS003G008082P01AtanRatio_exact : (q11EdgeS003G008082P01AtanReduced - (q11EdgeS003G008082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P01AtanReduced * ((q11EdgeS003G008082P01AtanIndex : Rat) / 4)) = q11EdgeS003G008082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P01AtanReduced = N3.frac (327275350000000) (2894491064312201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G008082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G008082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G008082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((327275350000000 : Int) * 1 - (0 : Int) * 2894491064312201) * (2894491064312201 : Int) = (327275350000000 : Int) * 2894491064312201 * 1 := rfl
  have hBridge16 : (q11EdgeS003G008082P01AtanReduced - ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (327275350000000) (2894491064312201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327275350000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2894491064312201 * 1 := rfl
  have hBridge22 : (q11EdgeS003G008082P01AtanReduced * ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P01AtanReduced * ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (327275350000000 : Int) * 1 * (2894491064312201 : Int) = (327275350000000 : Int) * 2894491064312201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P01AtanReduced - ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P01AtanReduced * ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (327275350000000) (2894491064312201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P01AtanRatio = N3.frac (327275350000000) (2894491064312201) := rfl
  have hInt35 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2894491064312201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (327275350000000 : Int) * 2894491064312201 = (327275350000000 : Int) * 2894491064312201 := rfl
  have hBridge38 : ((q11EdgeS003G008082P01AtanReduced - ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P01AtanReduced * ((q11EdgeS003G008082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P01AtanDown_exact : rdn q11EdgeS003G008082P01AtanRatio = q11EdgeS003G008082P01AtanDown := by
  have hBridge1 : q11EdgeS003G008082P01AtanRatio = N3.frac (327275350000000) (2894491064312201) := rfl
  have hInt2 : 0 < (2894491064312201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124319973637 : Int) * 2894491064312201 ≤ (327275350000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1635221742554963 rfl
  have hInt4 : (327275350000000 : Int) * 1099511627776 < ((124319973637 : Int)+1) * 2894491064312201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259269321757237 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P01AtanRatio) = N3.frac (124319973637) 1099511627776 := root129_rdn_cert (124319973637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124319973637 : Int) * 1099511627776 = (124319973637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P01AtanRatio) = q11EdgeS003G008082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P01AtanUp_exact : rup q11EdgeS003G008082P01AtanRatio = q11EdgeS003G008082P01AtanUp := by
  have hBridge1 : q11EdgeS003G008082P01AtanRatio = N3.frac (327275350000000) (2894491064312201) := rfl
  have hInt2 : 0 < (2894491064312201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124319973638 : Int)-1) * 2894491064312201 < (327275350000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1635221742554962 rfl
  have hInt4 : (327275350000000 : Int) * 1099511627776 ≤ (124319973638 : Int) * 2894491064312201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259269321757238 rfl
  have hBridge5 : (rup q11EdgeS003G008082P01AtanRatio) = N3.frac (124319973638) 1099511627776 := root129_rup_cert (124319973638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P01AtanUp = N3.frac (62159986819) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124319973638 : Int) * 549755813888 = (62159986819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P01AtanRatio) = q11EdgeS003G008082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P01AtanH0 : Rat := ((8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G008082P01AtanH1 : Rat := ((2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G008082P01AtanH2 : Rat := ((1213353886135049636785388768961022224314327303806505808531838922841703980013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G008082P01AtanH3 : Rat := ((143265004504898667206477027231015821622273868604879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G008082P01AtanH4 : Rat := ((13159084913154981546698015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G008082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P01AtanP1 : Rat := ((15455455845104375007769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082P01AtanP2 : Rat := ((238871115379970990672801517061856778810357361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082P01AtanP3 : Rat := ((3691861976425974218247964856937009863497736108948121409132041337609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082P01AtanP4 : Rat := ((57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082P01AtanP5 : Rat := ((881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082P01AtanP6 : Rat := ((13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082P01AtanH6_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 6 0 = q11EdgeS003G008082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P01AtanH5_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 5 1 = q11EdgeS003G008082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15455455845104375007769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH6)) = q11EdgeS003G008082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P01AtanDown ^ 2) 5 0 q11EdgeS003G008082P01AtanH6 q11EdgeS003G008082P01AtanH5 q11EdgeS003G008082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2c5a237d41e2aa1 : q11EdgeS003G008082P01AtanH4 = N3.frac (13159084913154981546698015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanH4_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 4 2 = q11EdgeS003G008082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH4 = N3.frac (13159084913154981546698015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2c5a237d41e2aa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15455455845104375007769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15455455845104375007769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH5) = N3.frac (-15455455845104375007769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15455455845104375007769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13159084913154981546698015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH5)) = N3.frac (13159084913154981546698015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13159084913154981546698015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13159084913154981546698015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH5)) = q11EdgeS003G008082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P01AtanDown ^ 2) 4 1 q11EdgeS003G008082P01AtanH5 q11EdgeS003G008082P01AtanH4 q11EdgeS003G008082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8e7d8ac48f61532 : q11EdgeS003G008082P01AtanH3 = N3.frac (143265004504898667206477027231015821622273868604879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanH3_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 3 3 = q11EdgeS003G008082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH3 = N3.frac (143265004504898667206477027231015821622273868604879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8e7d8ac48f61532
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P01AtanH4 = N3.frac (13159084913154981546698015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2c5a237d41e2aa1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15455455845104375007769 : Int) * (13159084913154981546698015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-203379655837245956526824458270885331951921878535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH4) = N3.frac (-203379655837245956526824458270885331951921878535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-203379655837245956526824458270885331951921878535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143265004504898667206477027231015821622273868604879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH4)) = N3.frac (143265004504898667206477027231015821622273868604879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143265004504898667206477027231015821622273868604879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143265004504898667206477027231015821622273868604879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH4)) = q11EdgeS003G008082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P01AtanDown ^ 2) 3 2 q11EdgeS003G008082P01AtanH4 q11EdgeS003G008082P01AtanH3 q11EdgeS003G008082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40d1dc27723addcd : q11EdgeS003G008082P01AtanH2 = N3.frac (1213353886135049636785388768961022224314327303806505808531838922841703980013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanH2_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 2 4 = q11EdgeS003G008082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH2 = N3.frac (1213353886135049636785388768961022224314327303806505808531838922841703980013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40d1dc27723addcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P01AtanH3 = N3.frac (143265004504898667206477027231015821622273868604879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8e7d8ac48f61532
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15455455845104375007769 : Int) * (143265004504898667206477027231015821622273868604879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2214225951274140723167279810764061430823807345659625889286834930816304951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH3) = N3.frac (-2214225951274140723167279810764061430823807345659625889286834930816304951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2214225951274140723167279810764061430823807345659625889286834930816304951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213353886135049636785388768961022224314327303806505808531838922841703980013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH3)) = N3.frac (1213353886135049636785388768961022224314327303806505808531838922841703980013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213353886135049636785388768961022224314327303806505808531838922841703980013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213353886135049636785388768961022224314327303806505808531838922841703980013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH3)) = q11EdgeS003G008082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P01AtanDown ^ 2) 2 3 q11EdgeS003G008082P01AtanH3 q11EdgeS003G008082P01AtanH2 q11EdgeS003G008082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4f069140c43a493 : q11EdgeS003G008082P01AtanH1 = N3.frac (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanH1_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 1 5 = q11EdgeS003G008082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH1 = N3.frac (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4f069140c43a493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P01AtanH2 = N3.frac (1213353886135049636785388768961022224314327303806505808531838922841703980013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40d1dc27723addcd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15455455845104375007769 : Int) * (1213353886135049636785388768961022224314327303806505808531838922841703980013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18752937411646061189511756007058661094899763085580340520532673615670572101707143470456055095720997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH2) = N3.frac (-18752937411646061189511756007058661094899763085580340520532673615670572101707143470456055095720997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18752937411646061189511756007058661094899763085580340520532673615670572101707143470456055095720997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH2)) = N3.frac (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH2)) = q11EdgeS003G008082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P01AtanDown ^ 2) 1 4 q11EdgeS003G008082P01AtanH2 q11EdgeS003G008082P01AtanH1 q11EdgeS003G008082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_be878fb485e4549f : q11EdgeS003G008082P01AtanH0 = N3.frac (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanH0_exact : hsum (-q11EdgeS003G008082P01AtanDown ^ 2) 0 6 = q11EdgeS003G008082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge8 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (-15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P01AtanH0 = N3.frac (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be878fb485e4549f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P01AtanH1 = N3.frac (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4f069140c43a493
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15455455845104375007769 : Int) * (2448312089077005083976738314618774031271223960236353608768300383418993211174932691806065155316024283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37839779387764901473561345054389504607348665642326188413920679766620242248709215884254175168505190460081714361188317654627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH1) = N3.frac (-37839779387764901473561345054389504607348665642326188413920679766620242248709215884254175168505190460081714361188317654627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37839779387764901473561345054389504607348665642326188413920679766620242248709215884254175168505190460081714361188317654627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH1)) = N3.frac (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P01AtanDown ^ 2)) * q11EdgeS003G008082P01AtanH1)) = q11EdgeS003G008082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P01AtanDown ^ 2) 0 5 q11EdgeS003G008082P01AtanH1 q11EdgeS003G008082P01AtanH0 q11EdgeS003G008082P01AtanH1_exact hBridge33
theorem q11EdgeS003G008082P01AtanP0_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a633c923fc0fc060 : q11EdgeS003G008082P01AtanP1 = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanP1_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP1 = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a633c923fc0fc060
  have hBridge2 : q11EdgeS003G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge10 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15455455845104375007769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01AtanP0 * (q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15455455845104375007769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15455455845104375007769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P01AtanP0 * (q11EdgeS003G008082P01AtanDown ^ 2)) = q11EdgeS003G008082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01AtanDown ^ 2) 0 q11EdgeS003G008082P01AtanP0 q11EdgeS003G008082P01AtanP1 q11EdgeS003G008082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_31d5dcbe6fabf1b9 : q11EdgeS003G008082P01AtanP2 = N3.frac (238871115379970990672801517061856778810357361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanP2_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP2 = N3.frac (238871115379970990672801517061856778810357361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31d5dcbe6fabf1b9
  have hBridge2 : q11EdgeS003G008082P01AtanP1 = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a633c923fc0fc060
  have hBridge3 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge10 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15455455845104375007769 : Int) * (15455455845104375007769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238871115379970990672801517061856778810357361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01AtanP1 * (q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (238871115379970990672801517061856778810357361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238871115379970990672801517061856778810357361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238871115379970990672801517061856778810357361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P01AtanP1 * (q11EdgeS003G008082P01AtanDown ^ 2)) = q11EdgeS003G008082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01AtanDown ^ 2) 1 q11EdgeS003G008082P01AtanP1 q11EdgeS003G008082P01AtanP2 q11EdgeS003G008082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5278c5364916d9c : q11EdgeS003G008082P01AtanP3 = N3.frac (3691861976425974218247964856937009863497736108948121409132041337609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanP3_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP3 = N3.frac (3691861976425974218247964856937009863497736108948121409132041337609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5278c5364916d9c
  have hBridge2 : q11EdgeS003G008082P01AtanP2 = N3.frac (238871115379970990672801517061856778810357361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31d5dcbe6fabf1b9
  have hBridge3 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge10 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238871115379970990672801517061856778810357361 : Int) * (15455455845104375007769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3691861976425974218247964856937009863497736108948121409132041337609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01AtanP2 * (q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (3691861976425974218247964856937009863497736108948121409132041337609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3691861976425974218247964856937009863497736108948121409132041337609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3691861976425974218247964856937009863497736108948121409132041337609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P01AtanP2 * (q11EdgeS003G008082P01AtanDown ^ 2)) = q11EdgeS003G008082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01AtanDown ^ 2) 2 q11EdgeS003G008082P01AtanP2 q11EdgeS003G008082P01AtanP3 q11EdgeS003G008082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2a078e996cae2a5 : q11EdgeS003G008082P01AtanP4 = N3.frac (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanP4_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP4 = N3.frac (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2a078e996cae2a5
  have hBridge2 : q11EdgeS003G008082P01AtanP3 = N3.frac (3691861976425974218247964856937009863497736108948121409132041337609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5278c5364916d9c
  have hBridge3 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge10 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3691861976425974218247964856937009863497736108948121409132041337609 : Int) * (15455455845104375007769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01AtanP3 * (q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P01AtanP3 * (q11EdgeS003G008082P01AtanDown ^ 2)) = q11EdgeS003G008082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01AtanDown ^ 2) 3 q11EdgeS003G008082P01AtanP3 q11EdgeS003G008082P01AtanP4 q11EdgeS003G008082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_45e845faa371c100 : q11EdgeS003G008082P01AtanP5 = N3.frac (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanP5_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP5 = N3.frac (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45e845faa371c100
  have hBridge2 : q11EdgeS003G008082P01AtanP4 = N3.frac (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2a078e996cae2a5
  have hBridge3 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge10 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57059409762871413563711350861384722925129977067356005670424816670626749416764768526884321 : Int) * (15455455845104375007769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01AtanP4 * (q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P01AtanP4 * (q11EdgeS003G008082P01AtanDown ^ 2)) = q11EdgeS003G008082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01AtanDown ^ 2) 4 q11EdgeS003G008082P01AtanP4 q11EdgeS003G008082P01AtanP5 q11EdgeS003G008082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c02577120615e132 : q11EdgeS003G008082P01AtanP6 = N3.frac (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanP6_exact : (q11EdgeS003G008082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P01AtanP6 = N3.frac (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c02577120615e132
  have hBridge2 : q11EdgeS003G008082P01AtanP5 = N3.frac (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45e845faa371c100
  have hBridge3 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124319973637 : Int) * (124319973637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15455455845104375007769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P01AtanDown ^ 2) = (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanDown) := pow_two q11EdgeS003G008082P01AtanDown
  have hBridge10 : (q11EdgeS003G008082P01AtanDown ^ 2) = N3.frac (15455455845104375007769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (881879188137776629083969135801894684949536116747791690296560451373231032380214450403380357572145282689739289849 : Int) * (15455455845104375007769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P01AtanP5 * (q11EdgeS003G008082P01AtanDown ^ 2)) = N3.frac (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P01AtanP5 * (q11EdgeS003G008082P01AtanDown ^ 2)) = q11EdgeS003G008082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P01AtanDown ^ 2) 5 q11EdgeS003G008082P01AtanP5 q11EdgeS003G008082P01AtanP6 q11EdgeS003G008082P01AtanP5_exact hBridge19
def q11EdgeS003G008082P01AtanSeries : QI := ⟨((17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Rat) / (45045 * 2 ^ 520)), ((17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G008082P01AtanShifted : QI := ⟨((17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Rat) / (45045 * 2 ^ 520)), ((17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G008082P01AtanPositive : QI := ⟨((4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G008082P01AtanValue : QI := ⟨((200414326637 : Rat) / 137438953472), ((801657306549 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1d54d80df7b01912 : q11EdgeS003G008082P01AtanSeries.lo = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6dc3af7e369e465 : q11EdgeS003G008082P01AtanSeries.hi = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanSeries_exact : atser q11EdgeS003G008082P01AtanRatio = q11EdgeS003G008082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P01AtanRatio q11EdgeS003G008082P01AtanDown q11EdgeS003G008082P01AtanUp q11EdgeS003G008082P01AtanH0 q11EdgeS003G008082P01AtanP6 q11EdgeS003G008082P01AtanSeries
    q11EdgeS003G008082P01AtanDown_exact q11EdgeS003G008082P01AtanUp_exact q11EdgeS003G008082P01AtanH0_exact q11EdgeS003G008082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01AtanDown = N3.frac (124319973637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P01AtanUp = N3.frac (62159986819) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P01AtanH0 = N3.frac (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be878fb485e4549f
  have hBridge7 : q11EdgeS003G008082P01AtanP6 = N3.frac (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c02577120615e132
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124319973637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124319973637 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (124319973637 : Int) * (8909656048183373361684198585936046639945081906510933283544313990646723768039645523507466973947172395465322776524381746893213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1107648205024894578066307634123041997245975013745244924462494961238450963423110034653273357973760638034943065925206781261488246814225681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanH0) = N3.frac (1107648205024894578066307634123041997245975013745244924462494961238450963423110034653273357973760638034943065925206781261488246814225681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124319973637 : Int) * (13629844852979900614393427624032017880480420479414787110194901860260538974962228825563704329019341708541763090681614456999573917836881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) = N3.frac (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) / (13 : Rat)) = N3.frac (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1107648205024894578066307634123041997245975013745244924462494961238450963423110034653273357973760638034943065925206781261488246814225681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanH0) - ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) / (13 : Rat))) = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1107648205024894578066307634123041997245975013745244924462494961238450963423110034653273357973760638034943065925206781261488246814225681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1694461952798861385272271024965728010545238490895521234727397613199392463318715290664841193847747335269006525147037949654785099585713849986306197 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17407838683362986749523529538459160747266726291446127099580024519995999814119740010764719576165469671845385859317637534692132877193157120154144122773904221548733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanH0) + ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) / (13 : Rat))) = N3.frac (17407838683362986749523529538459160747266726291446127099580024519995999814119740010764719576165469671845385859317637534692132877193157120154144122773904221548733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62159986819 : Int) * 1099511627776 - (124319973637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G008082P01AtanUp - q11EdgeS003G008082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17407838683362986749523529538459160747266726291446127099580024519995999814119740010764719576165469671845385859317637534692132877193157120154144122773904221548733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanH0) + ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P01AtanUp - q11EdgeS003G008082P01AtanDown)) = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082P01AtanSeries.lo = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d54d80df7b01912
  have hBridge52 : q11EdgeS003G008082P01AtanSeries.hi = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6dc3af7e369e465
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanH0) - ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) / (13 : Rat))) = q11EdgeS003G008082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanH0) + ((q11EdgeS003G008082P01AtanDown * q11EdgeS003G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P01AtanUp - q11EdgeS003G008082P01AtanDown)) = q11EdgeS003G008082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_89a8c576cac2494d : q11EdgeS003G008082P01AtanShifted.lo = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce76cc55a200608e : q11EdgeS003G008082P01AtanShifted.hi = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanShifted_exact : atanS q11EdgeS003G008082P01AtanReduced = q11EdgeS003G008082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P01AtanReduced q11EdgeS003G008082P01AtanRatio q11EdgeS003G008082P01AtanIndex q11EdgeS003G008082P01AtanSeries q11EdgeS003G008082P01AtanShifted
    q11EdgeS003G008082P01AtanIndex_exact q11EdgeS003G008082P01AtanRatio_exact q11EdgeS003G008082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01AtanSeries.lo = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d54d80df7b01912
  have hBridge5 : q11EdgeS003G008082P01AtanSeries.hi = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6dc3af7e369e465
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G008082P01AtanSeries.lo) = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G008082P01AtanSeries.hi) = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G008082P01AtanShifted.lo = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89a8c576cac2494d
  have hBridge17 : q11EdgeS003G008082P01AtanShifted.hi = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce76cc55a200608e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G008082P01AtanSeries.lo) = q11EdgeS003G008082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G008082P01AtanSeries.hi) = q11EdgeS003G008082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G008082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_85957ea67096d203 : q11EdgeS003G008082P01AtanPositive.lo = N3.frac (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8e35643523ef29e : q11EdgeS003G008082P01AtanPositive.hi = N3.frac (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P01AtanPositive_exact : atanP q11EdgeS003G008082P01AtanMagnitude = q11EdgeS003G008082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P01AtanMagnitude q11EdgeS003G008082P01AtanReduced q11EdgeS003G008082P01AtanShifted q11EdgeS003G008082P01AtanPositive
    q11EdgeS003G008082P01AtanReduced_exact q11EdgeS003G008082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01AtanMagnitude = N3.frac (2894491064312201) (327275350000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (327275350000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327275349999999 rfl
  have hInt7 : (1 : Int) * 327275350000000 < (2894491064312201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2567215714312200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P01AtanShifted.lo = N3.frac (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89a8c576cac2494d
  have hBridge24 : q11EdgeS003G008082P01AtanShifted.hi = N3.frac (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce76cc55a200608e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17407838683503605912972513408521744794482759467688572702916368145486450539366064880739855918523788860257880855158531938804496638521482574218617663585526062526653 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P01AtanShifted.hi) = N3.frac (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17407838683351244128190633429059223909063713796333048596838118557839338948660268220993920879201162322372020970284223319472863904202049459414015125793499119603523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P01AtanShifted.lo) = N3.frac (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P01AtanPositive.lo = N3.frac (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85957ea67096d203
  have hBridge46 : q11EdgeS003G008082P01AtanPositive.hi = N3.frac (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e35643523ef29e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P01AtanShifted.hi) = q11EdgeS003G008082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P01AtanShifted.lo) = q11EdgeS003G008082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P01AtanValue_exact : atanI q11EdgeS003G008082P01AtanArgument = q11EdgeS003G008082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P01AtanArgument q11EdgeS003G008082P01AtanMagnitude q11EdgeS003G008082P01AtanPositive q11EdgeS003G008082P01AtanValue
    q11EdgeS003G008082P01AtanMagnitude_exact q11EdgeS003G008082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01AtanArgument = N3.frac (2894491064312201) (327275350000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (327275350000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327275349999999 rfl
  have hInt7 : (0 : Int) * 327275350000000 ≤ (2894491064312201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2894491064312201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P01AtanPositive.lo = N3.frac (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85957ea67096d203
  have hBridge10 : q11EdgeS003G008082P01AtanPositive.hi = N3.frac (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e35643523ef29e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1603314613096 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 578306687089521829307646406934309881306391242459766551326297920676412670140412690225246519423188825501667327802784891852913213759542981032144699864182831040112748749737951232 rfl
  have hInt13 : (4300246422560087859639374582496721949181549262148404417433186040196308355546907659914347839043231619538632498546919176567812127299834400987956519784487826808459004057513186807 : Int) * 1099511627776 < ((1603314613096 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2370690911564112381387236190937674194925581576820430517519199272841394267040558616269091506753218229675566485927733976119290612662645169569598970641086007359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P01AtanPositive.lo) = N3.frac (1603314613096) 1099511627776 := root129_rdn_cert (1603314613096 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1603314613098 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 824567321437064995526472293141607049117423550904542810326741172918917280218530885293931074532545079607675303383443537874343240790366351344229161769504335545878453218101428223 rfl
  have hInt17 : (4300246422562993930073085481963503168128911112411848888787823260014127942703608379290787258237700977602435439533710723778582038401862413319543508951999672081943682187871562249 : Int) * 1099511627776 ≤ (1603314613098 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2124430277216569215168410304730377027114549268375654258518756020598889656962440421200406951643861975569558510347075330097860585631821799257514508735764502854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G008082P01AtanPositive.hi) = N3.frac (1603314613098) 1099511627776 := root129_rup_cert (1603314613098 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P01AtanValue.lo = N3.frac (200414326637) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G008082P01AtanValue.hi = N3.frac (801657306549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603314613096 : Int) * 137438953472 = (200414326637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P01AtanPositive.lo) = q11EdgeS003G008082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603314613098 : Int) * 549755813888 = (801657306549 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P01AtanPositive.hi) = q11EdgeS003G008082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P01 : EV := ⟨⟨((-292464662123 : Rat) / 1099511627776), ((-292464662119 : Rat) / 1099511627776)⟩, ⟨((1544874777065 : Rat) / 2199023255552), ((1544874777067 : Rat) / 2199023255552)⟩, ⟨((200414326637 : Rat) / 137438953472), ((801657306549 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G008082P01AtU_exact : edge q11EdgeS003G008082P01U q11EdgeS003G008082Y = q11EdgeS003G008082P01 := by
  refine q11Edge082_exact q11EdgeS003G008082P01U q11EdgeS003G008082Y q11EdgeS003G008082P01LogArgument q11EdgeS003G008082P01AtanArgument q11EdgeS003G008082P01LogValue q11EdgeS003G008082P01AtanValue q11EdgeS003G008082P01
    q11EdgeS003G008082P01LogArgument_exact q11EdgeS003G008082P01AtanArgument_exact q11EdgeS003G008082P01LogValue_exact q11EdgeS003G008082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P01U = N3.frac (20261437450185407) (10100081016402500) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (10100081016402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10100081016402499 rfl
  have hInt18 : (0 : Int) * 10100081016402500 ≤ (20261437450185407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20261437450185407 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P01LogValue.lo = N3.frac (1544874777065) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082P01LogValue.hi = N3.frac (1544874777067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1544874777065 : Int) * (2199023255552 : Int) = (1544874777065 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) = N3.frac (1544874777065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1544874777067 : Int) * (2199023255552 : Int) = (1544874777067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) = N3.frac (1544874777067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P01AtanValue.lo = N3.frac (200414326637) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G008082P01AtanValue.hi = N3.frac (801657306549) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1544874777065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-654148478487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) - (1 : Rat)) = N3.frac (-654148478487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20261437450185407 : Int) * (-654148478487 : Int) * (22210313038028378661191680000 : Int) = (-13253988479998304845100839209 : Int) * 10100081016402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) - (1 : Rat))) = N3.frac (-13253988479998304845100839209) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (17351807060959670829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (200414326637 : Int) * (17351807060959670829056 : Int) = (5739183528324618570625 : Int) * 4040032406561 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.lo) = N3.frac (5739183528324618570625) (17351807060959670829056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (17351807060959670829056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22210313038028378661191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13253988479998304845100839209 : Int) * 17351807060959670829056 + (5739183528324618570625 : Int) * 22210313038028378661191680000) * (22210313038028378661191680000 : Int) = (-5907833563742793074700839209 : Int) * 22210313038028378661191680000 * 17351807060959670829056 := rfl
  have hBridge57 : ((q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.lo)) = N3.frac (-5907833563742793074700839209) (22210313038028378661191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1544874777067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-654148478485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) - (1 : Rat)) = N3.frac (-654148478485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4442062607605675732238336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20261437450185407 : Int) * (-654148478485 : Int) * (4442062607605675732238336000 : Int) = (-2650797695991556394040093679 : Int) * 10100081016402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) - (1 : Rat))) = N3.frac (-2650797695991556394040093679) (4442062607605675732238336000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (801657306549 : Int) * (69407228243838683316224 : Int) = (22956734113327110875625 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.hi) = N3.frac (22956734113327110875625) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4442062607605675732238336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4442062607605675732238336000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2650797695991556394040093679 : Int) * 69407228243838683316224 + (22956734113327110875625 : Int) * 4442062607605675732238336000) * (4442062607605675732238336000 : Int) = (-1181566712738621298000093679 : Int) * 4442062607605675732238336000 * 69407228243838683316224 := rfl
  have hBridge77 : ((q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.hi)) = N3.frac (-1181566712738621298000093679) (4442062607605675732238336000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22210313038028378661191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-292464662123 : Int) * 22210313038028378661191680000 ≤ (-5907833563742793074700839209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12505946677868100817902370816 rfl
  have hInt80 : (-5907833563742793074700839209 : Int) * 1099511627776 < ((-292464662123 : Int)+1) * 22210313038028378661191680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9704366360160277843289309183 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.lo))) = N3.frac (-292464662123) 1099511627776 := root129_rdn_cert (-292464662123 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4442062607605675732238336000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-292464662119 : Int)-1) * 4442062607605675732238336000 < (-1181566712738621298000093679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101197037263555153253892095 rfl
  have hInt84 : (-1181566712738621298000093679 : Int) * 1099511627776 ≤ (-292464662119 : Int) * 4442062607605675732238336000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4340865570342120578984443904 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.hi))) = N3.frac (-292464662119) 1099511627776 := root129_rup_cert (-292464662119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P01.g.lo = N3.frac (-292464662123) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-292464662123 : Int) * 1099511627776 = (-292464662123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.lo))) = q11EdgeS003G008082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P01.g.hi = N3.frac (-292464662119) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-292464662119 : Int) * 1099511627776 = (-292464662119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P01AtanValue.hi))) = q11EdgeS003G008082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P01.l.lo = N3.frac (1544874777065) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1544874777065 : Int) * 2199023255552 = (1544874777065 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.lo) = q11EdgeS003G008082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P01.l.hi = N3.frac (1544874777067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1544874777067 : Int) * 2199023255552 = (1544874777067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P01LogValue.hi) = q11EdgeS003G008082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P01.a.lo = N3.frac (200414326637) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200414326637 : Int) * 137438953472 = (200414326637 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G008082P01AtanValue.lo = q11EdgeS003G008082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P01.a.hi = N3.frac (801657306549) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801657306549 : Int) * 549755813888 = (801657306549 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G008082P01AtanValue.hi = q11EdgeS003G008082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P01_exact : edge (q11EdgeS003G008082X - pinnedEdge 1) q11EdgeS003G008082Y = q11EdgeS003G008082P01 := by
  rw [q11EdgeS003G008082P01U_exact]
  exact q11EdgeS003G008082P01AtU_exact

end Li2Lean.P0.Q11Data
end
