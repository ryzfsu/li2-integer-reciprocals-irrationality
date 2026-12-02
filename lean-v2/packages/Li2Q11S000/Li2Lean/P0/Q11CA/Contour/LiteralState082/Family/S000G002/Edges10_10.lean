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
def q11EdgeS000G002082F01U : Rat := ((4883006203548992846629 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082F01LogArgument : Rat := ((23843779710612344169886087425023812716663641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082F01AtanArgument : Rat := ((4883006203548992846629 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082F01U_exact : q11EdgeS000G002082X + frequencyEdge 1 = q11EdgeS000G002082F01U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 2 + (3 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (4883006203548992846629 : Int) * 1250004595902350605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G002082X + frequencyEdge 1) = N3.frac (4883006203548992846629) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082F01U = N3.frac (4883006203548992846629) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4883006203548992846629 : Int) * 1250004595902350605000 = (4883006203548992846629 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X + frequencyEdge 1) = q11EdgeS000G002082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082F01LogArgument_exact : q11EdgeS000G002082F01U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082F01LogArgument := by
  have hBridge1 : q11EdgeS000G002082F01U = N3.frac (4883006203548992846629) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4883006203548992846629 : Int) * (4883006203548992846629 : Int) * (1562511489776998830916296564343866025000000 : Int) = (23843749583897948160285462425023812716663641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082F01U * q11EdgeS000G002082F01U) = N3.frac (23843749583897948160285462425023812716663641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01U ^ 2) = (q11EdgeS000G002082F01U * q11EdgeS000G002082F01U) := pow_two q11EdgeS000G002082F01U
  have hBridge8 : (q11EdgeS000G002082F01U ^ 2) = N3.frac (23843749583897948160285462425023812716663641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((23843749583897948160285462425023812716663641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (23843779710612344169886087425023812716663641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082F01U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (23843779710612344169886087425023812716663641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082F01LogArgument = N3.frac (23843779710612344169886087425023812716663641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23843779710612344169886087425023812716663641 : Int) * 1562511489776998830916296564343866025000000 = (23843779710612344169886087425023812716663641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082F01U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082F01AtanArgument_exact : q11EdgeS000G002082F01U / q11EdgeS000G002082Y = q11EdgeS000G002082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G002082F01U = N3.frac (4883006203548992846629) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4883006203548992846629 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (4883006203548992846629 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082F01U / q11EdgeS000G002082Y) = N3.frac (4883006203548992846629) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082F01AtanArgument = N3.frac (4883006203548992846629) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883006203548992846629 : Int) * 5488780775000000000 = (4883006203548992846629 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082F01U / q11EdgeS000G002082Y) = q11EdgeS000G002082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082F01LogK : Int := 4
def q11EdgeS000G002082F01LogDown : Rat := ((524326405227 : Rat) / 549755813888)
def q11EdgeS000G002082F01LogUp : Rat := ((1048652810455 : Rat) / 1099511627776)
def q11EdgeS000G002082F01LogY : Rat := ((-25429408661 : Rat) / 1074082219115)
theorem q11EdgeS000G002082F01LogK_exact : logRed q11EdgeS000G002082F01LogArgument = q11EdgeS000G002082F01LogK := by
  have hBridge1 : q11EdgeS000G002082F01LogArgument = N3.frac (23843779710612344169886087425023812716663641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-266964233981999266165258546287849081398039 : Int) * 23843779710612344169886087425023812716663641 + (4073849329957652831931803760638777027768480 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082F01LogArgument.num = (23843779710612344169886087425023812716663641 : Int) ∧ q11EdgeS000G002082F01LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-266964233981999266165258546287849081398039) (4073849329957652831931803760638777027768480) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23843779710612344169886087425023812716663641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23843779710612344169886087425023812716663641 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23843779710612344169886087425023812716663641 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000183836431981294660745029501856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23843779710612344169886087425023812716663641 : Int) * 1 * (25000183836431981294660745029501856400000000 : Int) = (23843779710612344169886087425023812716663641 : Int) * 1562511489776998830916296564343866025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082F01LogArgument / pow2z (4 : Int)) = N3.frac (23843779710612344169886087425023812716663641) (25000183836431981294660745029501856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25000183836431981294660745029501856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000183836431981294660745029501856399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23843779710612344169886087425023812716663641 : Int) * 3 ≤ (4 : Int) * 25000183836431981294660745029501856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28469396213890892668984717842935987450009077 rfl
  have hBridge42 : (q11EdgeS000G002082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25000183836431981294660745029501856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000183836431981294660745029501856399999999 rfl
  have hInt45 : (2 : Int) * 25000183836431981294660745029501856400000000 ≤ (23843779710612344169886087425023812716663641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21530971458973069920336772216067725349990923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G002082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23843779710612344169886087425023812716663641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G002082F01LogDown_exact : rdn (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK) = q11EdgeS000G002082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogArgument = N3.frac (23843779710612344169886087425023812716663641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25000183836431981294660745029501856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23843779710612344169886087425023812716663641 : Int) * 1 * (25000183836431981294660745029501856400000000 : Int) = (23843779710612344169886087425023812716663641 : Int) * 1562511489776998830916296564343866025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK) = N3.frac (23843779710612344169886087425023812716663641) (25000183836431981294660745029501856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000183836431981294660745029501856400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048652810454 : Int) * 25000183836431981294660745029501856400000000 ≤ (23843779710612344169886087425023812716663641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6679739697047685527143818190281790184892416 rfl
  have hInt18 : (23843779710612344169886087425023812716663641 : Int) * 1099511627776 < ((1048652810454 : Int)+1) * 25000183836431981294660745029501856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18320444139384295767516926839220066215107583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK)) = N3.frac (1048652810454) 1099511627776 := root129_rdn_cert (1048652810454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F01LogDown = N3.frac (524326405227) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048652810454 : Int) * 549755813888 = (524326405227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK)) = q11EdgeS000G002082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F01LogUp_exact : rup (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK) = q11EdgeS000G002082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogArgument = N3.frac (23843779710612344169886087425023812716663641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25000183836431981294660745029501856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23843779710612344169886087425023812716663641 : Int) * 1 * (25000183836431981294660745029501856400000000 : Int) = (23843779710612344169886087425023812716663641 : Int) * 1562511489776998830916296564343866025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK) = N3.frac (23843779710612344169886087425023812716663641) (25000183836431981294660745029501856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25000183836431981294660745029501856400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048652810455 : Int)-1) * 25000183836431981294660745029501856400000000 < (23843779710612344169886087425023812716663641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6679739697047685527143818190281790184892415 rfl
  have hInt18 : (23843779710612344169886087425023812716663641 : Int) * 1099511627776 ≤ (1048652810455 : Int) * 25000183836431981294660745029501856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18320444139384295767516926839220066215107584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK)) = N3.frac (1048652810455) 1099511627776 := root129_rup_cert (1048652810455 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F01LogUp = N3.frac (1048652810455) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048652810455 : Int) * 1099511627776 = (1048652810455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082F01LogArgument / pow2z q11EdgeS000G002082F01LogK)) = q11EdgeS000G002082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F01LogY_exact : logCoordinate q11EdgeS000G002082F01LogDown = q11EdgeS000G002082F01LogY := by
  have hBridge1 : q11EdgeS000G002082F01LogDown = N3.frac (524326405227) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524326405227 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25429408661 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082F01LogDown - (1 : Rat)) = N3.frac (-25429408661) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524326405227 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1074082219115 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082F01LogDown + (1 : Rat)) = N3.frac (1074082219115) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25429408661 : Int) * 549755813888 * (1074082219115 : Int) = (-25429408661 : Int) * 549755813888 * (1074082219115 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082F01LogDown - (1 : Rat)) / (q11EdgeS000G002082F01LogDown + (1 : Rat))) = N3.frac (-25429408661) (1074082219115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082F01LogDown = ((q11EdgeS000G002082F01LogDown - (1 : Rat)) / (q11EdgeS000G002082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082F01LogDown = N3.frac (-25429408661) (1074082219115) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt23 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25429408661 : Int) * 1074082219115 = (-25429408661 : Int) * 1074082219115 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082F01LogDown = q11EdgeS000G002082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082F01LogH0 : Rat := ((1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188 : Rat) / 1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125)
def q11EdgeS000G002082F01LogH1 : Rat := ((409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303 : Rat) / 1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125)
def q11EdgeS000G002082F01LogH2 : Rat := ((212893457721644577287348282604437407696735956347745601166649083288632134368 : Rat) / 1064041084910773062030921997092023741419731925389677722158496408562004328125)
def q11EdgeS000G002082F01LogH3 : Rat := ((131817990393843457689331075075927984069120238520383 : Rat) / 922323646246807231830769418140637512395994300633125)
def q11EdgeS000G002082F01LogH4 : Rat := ((12695998641032664861531764 : Rat) / 114211608728481284266939275)
def q11EdgeS000G002082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F01LogP1 : Rat := ((646654824848141812921 : Rat) / 1153652613419002871383225)
def q11EdgeS000G002082F01LogP2 : Rat := ((418162462499380966242284896632920562552241 : Rat) / 1330914352448495284027084297461237391624811400625)
def q11EdgeS000G002082F01LogP3 : Rat := ((270406773945604867874089330738991652142822729234620864511305961 : Rat) / 1535412820939066467577088018891809150677823846161151114225824543379515625)
def q11EdgeS000G002082F01LogP4 : Rat := ((174859845043546192889006831207953232888758207348312073838662849005317212463854122081 : Rat) / 1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625)
def q11EdgeS000G002082F01LogP5 : Rat := ((113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601 : Rat) / 2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625)
def q11EdgeS000G002082F01LogP6 : Rat := ((73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521 : Rat) / 2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625)
theorem q11EdgeS000G002082F01LogH6_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 6 0 = q11EdgeS000G002082F01LogH6 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082F01LogH5_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 5 1 = q11EdgeS000G002082F01LogH5 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646654824848141812921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153652613419002871383225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH6)) = q11EdgeS000G002082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 5 0 q11EdgeS000G002082F01LogH6 q11EdgeS000G002082F01LogH5 q11EdgeS000G002082F01LogH6_exact hBridge32
theorem q11EdgeS000G002082F01LogH4_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 4 2 = q11EdgeS000G002082F01LogH4 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH4 = N3.frac (12695998641032664861531764) (114211608728481284266939275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12690178747609031585215475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646654824848141812921 : Int) * (1 : Int) * (12690178747609031585215475 : Int) = (646654824848141812921 : Int) * 1153652613419002871383225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH5) = N3.frac (646654824848141812921) (12690178747609031585215475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12690178747609031585215475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114211608728481284266939275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12690178747609031585215475 + (646654824848141812921 : Int) * 9) * (114211608728481284266939275 : Int) = (12695998641032664861531764 : Int) * 9 * 12690178747609031585215475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH5)) = N3.frac (12695998641032664861531764) (114211608728481284266939275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114211608728481284266939275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114211608728481284266939275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12695998641032664861531764 : Int) * 114211608728481284266939275 = (12695998641032664861531764 : Int) * 114211608728481284266939275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH5)) = q11EdgeS000G002082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 4 1 q11EdgeS000G002082F01LogH5 q11EdgeS000G002082F01LogH4 q11EdgeS000G002082F01LogH5_exact hBridge32
theorem q11EdgeS000G002082F01LogH3_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 3 3 = q11EdgeS000G002082F01LogH3 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH3 = N3.frac (131817990393843457689331075075927984069120238520383) (922323646246807231830769418140637512395994300633125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F01LogH4 = N3.frac (12695998641032664861531764) (114211608728481284266939275) := rfl
  have hInt19 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114211608728481284266939275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131760520892401033118681345448662501770856328661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646654824848141812921 : Int) * (12695998641032664861531764 : Int) * (131760520892401033118681345448662501770856328661875 : Int) = (8209928777489224378532803895068899751987122644 : Int) * 1153652613419002871383225 * 114211608728481284266939275 := rfl
  have hBridge23 : ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH4) = N3.frac (8209928777489224378532803895068899751987122644) (131760520892401033118681345448662501770856328661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131760520892401033118681345448662501770856328661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (922323646246807231830769418140637512395994300633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131760520892401033118681345448662501770856328661875 + (8209928777489224378532803895068899751987122644 : Int) * 7) * (922323646246807231830769418140637512395994300633125 : Int) = (131817990393843457689331075075927984069120238520383 : Int) * 7 * 131760520892401033118681345448662501770856328661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH4)) = N3.frac (131817990393843457689331075075927984069120238520383) (922323646246807231830769418140637512395994300633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (922323646246807231830769418140637512395994300633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (922323646246807231830769418140637512395994300633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131817990393843457689331075075927984069120238520383 : Int) * 922323646246807231830769418140637512395994300633125 = (131817990393843457689331075075927984069120238520383 : Int) * 922323646246807231830769418140637512395994300633125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH4)) = q11EdgeS000G002082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 3 2 q11EdgeS000G002082F01LogH4 q11EdgeS000G002082F01LogH3 q11EdgeS000G002082F01LogH4_exact hBridge32
theorem q11EdgeS000G002082F01LogH2_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 2 4 = q11EdgeS000G002082F01LogH2 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH2 = N3.frac (212893457721644577287348282604437407696735956347745601166649083288632134368) (1064041084910773062030921997092023741419731925389677722158496408562004328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F01LogH3 = N3.frac (131817990393843457689331075075927984069120238520383) (922323646246807231830769418140637512395994300633125) := rfl
  have hInt19 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (922323646246807231830769418140637512395994300633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646654824848141812921 : Int) * (131817990393843457689331075075927984069120238520383 : Int) * (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) = (85240739489964881163883186032659412789571269810056734949801576231268743 : Int) * 1153652613419002871383225 * 922323646246807231830769418140637512395994300633125 := rfl
  have hBridge23 : ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH3) = N3.frac (85240739489964881163883186032659412789571269810056734949801576231268743) (1064041084910773062030921997092023741419731925389677722158496408562004328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1064041084910773062030921997092023741419731925389677722158496408562004328125 + (85240739489964881163883186032659412789571269810056734949801576231268743 : Int) * 5) * (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) = (212893457721644577287348282604437407696735956347745601166649083288632134368 : Int) * 5 * 1064041084910773062030921997092023741419731925389677722158496408562004328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH3)) = N3.frac (212893457721644577287348282604437407696735956347745601166649083288632134368) (1064041084910773062030921997092023741419731925389677722158496408562004328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212893457721644577287348282604437407696735956347745601166649083288632134368 : Int) * 1064041084910773062030921997092023741419731925389677722158496408562004328125 = (212893457721644577287348282604437407696735956347745601166649083288632134368 : Int) * 1064041084910773062030921997092023741419731925389677722158496408562004328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH3)) = q11EdgeS000G002082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 2 3 q11EdgeS000G002082F01LogH3 q11EdgeS000G002082F01LogH2 q11EdgeS000G002082F01LogH3_exact hBridge32
theorem q11EdgeS000G002082F01LogH1_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 1 5 = q11EdgeS000G002082F01LogH1 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH1 = N3.frac (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303) (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F01LogH2 = N3.frac (212893457721644577287348282604437407696735956347745601166649083288632134368) (1064041084910773062030921997092023741419731925389677722158496408562004328125) := rfl
  have hInt19 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1064041084910773062030921997092023741419731925389677722158496408562004328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646654824848141812921 : Int) * (212893457721644577287348282604437407696735956347745601166649083288632134368 : Int) * (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) = (137668581614305358307360499076375006258012425709702347510217329708556520193526574385133190568928 : Int) * 1153652613419002871383225 * 1064041084910773062030921997092023741419731925389677722158496408562004328125 := rfl
  have hBridge23 : ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH2) = N3.frac (137668581614305358307360499076375006258012425709702347510217329708556520193526574385133190568928) (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 + (137668581614305358307360499076375006258012425709702347510217329708556520193526574385133190568928 : Int) * 3) * (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) = (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303 : Int) * 3 * 1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH2)) = N3.frac (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303) (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303 : Int) * 1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 = (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303 : Int) * 1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH2)) = q11EdgeS000G002082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 1 4 q11EdgeS000G002082F01LogH2 q11EdgeS000G002082F01LogH1 q11EdgeS000G002082F01LogH2_exact hBridge32
theorem q11EdgeS000G002082F01LogH0_exact : hsum (q11EdgeS000G002082F01LogY ^ 2) 0 6 = q11EdgeS000G002082F01LogH0 := by
  have hBridge1 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt2 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge6 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge8 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F01LogH0 = N3.frac (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188) (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F01LogH1 = N3.frac (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303) (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125) := rfl
  have hInt19 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (646654824848141812921 : Int) * (409315594712449133594747388942323043340365261317690648510925853444802364174718267172710185030803303 : Int) * (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) = (264685904206391795649917749976002229922981244837036702791594679793503308937070176463846295418379601829030541635374878063 : Int) * 1153652613419002871383225 * 1227533778392504484709320085329740005002321746675942838490246908345281422963574221794975155520703125 := rfl
  have hBridge23 : ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH1) = N3.frac (264685904206391795649917749976002229922981244837036702791594679793503308937070176463846295418379601829030541635374878063) (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 + (264685904206391795649917749976002229922981244837036702791594679793503308937070176463846295418379601829030541635374878063 : Int) * 1) * (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) = (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188 : Int) * 1 * 1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH1)) = N3.frac (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188) (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188 : Int) * 1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 = (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188 : Int) * 1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F01LogY ^ 2) * q11EdgeS000G002082F01LogH1)) = q11EdgeS000G002082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 0 5 q11EdgeS000G002082F01LogH1 q11EdgeS000G002082F01LogH0 q11EdgeS000G002082F01LogH1_exact hBridge32
theorem q11EdgeS000G002082F01LogP0_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F01LogP0 := by
  have hBridge1 : q11EdgeS000G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082F01LogP1_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F01LogP1 := by
  have hBridge1 : q11EdgeS000G002082F01LogP1 = N3.frac (646654824848141812921) (1153652613419002871383225) := rfl
  have hBridge2 : q11EdgeS000G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt4 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge8 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge10 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (646654824848141812921 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1 * 1153652613419002871383225 := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogP0 * (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (646654824848141812921 : Int) * 1153652613419002871383225 = (646654824848141812921 : Int) * 1153652613419002871383225 := rfl
  have hBridge19 : (q11EdgeS000G002082F01LogP0 * (q11EdgeS000G002082F01LogY ^ 2)) = q11EdgeS000G002082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 0 q11EdgeS000G002082F01LogP0 q11EdgeS000G002082F01LogP1 q11EdgeS000G002082F01LogP0_exact hBridge19
theorem q11EdgeS000G002082F01LogP2_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F01LogP2 := by
  have hBridge1 : q11EdgeS000G002082F01LogP2 = N3.frac (418162462499380966242284896632920562552241) (1330914352448495284027084297461237391624811400625) := rfl
  have hBridge2 : q11EdgeS000G002082F01LogP1 = N3.frac (646654824848141812921) (1153652613419002871383225) := rfl
  have hBridge3 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt4 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge8 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge10 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge9.trans hBridge8
  have hInt11 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1330914352448495284027084297461237391624811400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646654824848141812921 : Int) * (646654824848141812921 : Int) * (1330914352448495284027084297461237391624811400625 : Int) = (418162462499380966242284896632920562552241 : Int) * 1153652613419002871383225 * 1153652613419002871383225 := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogP1 * (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (418162462499380966242284896632920562552241) (1330914352448495284027084297461237391624811400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1330914352448495284027084297461237391624811400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1330914352448495284027084297461237391624811400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418162462499380966242284896632920562552241 : Int) * 1330914352448495284027084297461237391624811400625 = (418162462499380966242284896632920562552241 : Int) * 1330914352448495284027084297461237391624811400625 := rfl
  have hBridge19 : (q11EdgeS000G002082F01LogP1 * (q11EdgeS000G002082F01LogY ^ 2)) = q11EdgeS000G002082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 1 q11EdgeS000G002082F01LogP1 q11EdgeS000G002082F01LogP2 q11EdgeS000G002082F01LogP1_exact hBridge19
theorem q11EdgeS000G002082F01LogP3_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F01LogP3 := by
  have hBridge1 : q11EdgeS000G002082F01LogP3 = N3.frac (270406773945604867874089330738991652142822729234620864511305961) (1535412820939066467577088018891809150677823846161151114225824543379515625) := rfl
  have hBridge2 : q11EdgeS000G002082F01LogP2 = N3.frac (418162462499380966242284896632920562552241) (1330914352448495284027084297461237391624811400625) := rfl
  have hBridge3 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt4 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge8 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge10 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge9.trans hBridge8
  have hInt11 : (1330914352448495284027084297461237391624811400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1535412820939066467577088018891809150677823846161151114225824543379515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418162462499380966242284896632920562552241 : Int) * (646654824848141812921 : Int) * (1535412820939066467577088018891809150677823846161151114225824543379515625 : Int) = (270406773945604867874089330738991652142822729234620864511305961 : Int) * 1330914352448495284027084297461237391624811400625 * 1153652613419002871383225 := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogP2 * (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (270406773945604867874089330738991652142822729234620864511305961) (1535412820939066467577088018891809150677823846161151114225824543379515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1535412820939066467577088018891809150677823846161151114225824543379515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1535412820939066467577088018891809150677823846161151114225824543379515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270406773945604867874089330738991652142822729234620864511305961 : Int) * 1535412820939066467577088018891809150677823846161151114225824543379515625 = (270406773945604867874089330738991652142822729234620864511305961 : Int) * 1535412820939066467577088018891809150677823846161151114225824543379515625 := rfl
  have hBridge19 : (q11EdgeS000G002082F01LogP2 * (q11EdgeS000G002082F01LogY ^ 2)) = q11EdgeS000G002082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 2 q11EdgeS000G002082F01LogP2 q11EdgeS000G002082F01LogP3 q11EdgeS000G002082F01LogP2_exact hBridge19
theorem q11EdgeS000G002082F01LogP4_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F01LogP4 := by
  have hBridge1 : q11EdgeS000G002082F01LogP4 = N3.frac (174859845043546192889006831207953232888758207348312073838662849005317212463854122081) (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625) := rfl
  have hBridge2 : q11EdgeS000G002082F01LogP3 = N3.frac (270406773945604867874089330738991652142822729234620864511305961) (1535412820939066467577088018891809150677823846161151114225824543379515625) := rfl
  have hBridge3 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt4 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge8 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge10 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge9.trans hBridge8
  have hInt11 : (1535412820939066467577088018891809150677823846161151114225824543379515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270406773945604867874089330738991652142822729234620864511305961 : Int) * (646654824848141812921 : Int) * (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 : Int) = (174859845043546192889006831207953232888758207348312073838662849005317212463854122081 : Int) * 1535412820939066467577088018891809150677823846161151114225824543379515625 * 1153652613419002871383225 := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogP3 * (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (174859845043546192889006831207953232888758207348312073838662849005317212463854122081) (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174859845043546192889006831207953232888758207348312073838662849005317212463854122081 : Int) * 1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 = (174859845043546192889006831207953232888758207348312073838662849005317212463854122081 : Int) * 1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 := rfl
  have hBridge19 : (q11EdgeS000G002082F01LogP3 * (q11EdgeS000G002082F01LogY ^ 2)) = q11EdgeS000G002082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 3 q11EdgeS000G002082F01LogP3 q11EdgeS000G002082F01LogP4 q11EdgeS000G002082F01LogP3_exact hBridge19
theorem q11EdgeS000G002082F01LogP5_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F01LogP5 := by
  have hBridge1 : q11EdgeS000G002082F01LogP5 = N3.frac (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601) (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625) := rfl
  have hBridge2 : q11EdgeS000G002082F01LogP4 = N3.frac (174859845043546192889006831207953232888758207348312073838662849005317212463854122081) (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625) := rfl
  have hBridge3 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt4 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge8 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge10 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge9.trans hBridge8
  have hInt11 : (1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174859845043546192889006831207953232888758207348312073838662849005317212463854122081 : Int) * (646654824848141812921 : Int) * (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 : Int) = (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601 : Int) * 1771333013553397524833073716204531031749382029835415351356777645519886613223050825100974250390625 * 1153652613419002871383225 := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogP4 * (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601) (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601 : Int) * 2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 = (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601 : Int) * 2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 := rfl
  have hBridge19 : (q11EdgeS000G002082F01LogP4 * (q11EdgeS000G002082F01LogY ^ 2)) = q11EdgeS000G002082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 4 q11EdgeS000G002082F01LogP4 q11EdgeS000G002082F01LogP5 q11EdgeS000G002082F01LogP4_exact hBridge19
theorem q11EdgeS000G002082F01LogP6_exact : (q11EdgeS000G002082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F01LogP6 := by
  have hBridge1 : q11EdgeS000G002082F01LogP6 = N3.frac (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521) (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625) := rfl
  have hBridge2 : q11EdgeS000G002082F01LogP5 = N3.frac (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601) (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625) := rfl
  have hBridge3 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hInt4 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge8 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge10 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge9.trans hBridge8
  have hInt11 : (2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113073962469607581680829168197266517565777845447432558706030955433668701507844815823742941028658197208601 : Int) * (646654824848141812921 : Int) * (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 : Int) = (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521 : Int) * 2043502960321235088406182450349330116515752940258935507652063244093645561613646827948828339257491530213190603590322265625 * 1153652613419002871383225 := rfl
  have hBridge15 : (q11EdgeS000G002082F01LogP5 * (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521) (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521 : Int) * 2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 = (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521 : Int) * 2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 := rfl
  have hBridge19 : (q11EdgeS000G002082F01LogP5 * (q11EdgeS000G002082F01LogY ^ 2)) = q11EdgeS000G002082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01LogY ^ 2) 5 q11EdgeS000G002082F01LogP5 q11EdgeS000G002082F01LogP6 q11EdgeS000G002082F01LogP5_exact hBridge19
def q11EdgeS000G002082F01LogPositive : QI := ⟨((2996420884219 : Rat) / 1099511627776), ((2996420884221 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F01LogPositive_exact : logPos q11EdgeS000G002082F01LogArgument q11EdgeS000G002082F01LogK = q11EdgeS000G002082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082F01LogArgument q11EdgeS000G002082F01LogK q11EdgeS000G002082F01LogDown q11EdgeS000G002082F01LogUp q11EdgeS000G002082F01LogY q11EdgeS000G002082F01LogH0 q11EdgeS000G002082F01LogP6 q11EdgeS000G002082F01LogPositive
    q11EdgeS000G002082F01LogDown_exact q11EdgeS000G002082F01LogUp_exact q11EdgeS000G002082F01LogY_exact q11EdgeS000G002082F01LogH0_exact q11EdgeS000G002082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01LogDown = N3.frac (524326405227) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082F01LogUp = N3.frac (1048652810455) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082F01LogY = N3.frac (-25429408661) (1074082219115) := rfl
  have hBridge7 : q11EdgeS000G002082F01LogH0 = N3.frac (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188) (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125) := rfl
  have hBridge8 : q11EdgeS000G002082F01LogP6 = N3.frac (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521) (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524326405227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524326405226 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1074082219115 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074082219114 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25429408661 : Int) * 1 < (0 : Int) * 1074082219115 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25429408660 rfl
  have hBridge16 : q11EdgeS000G002082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082F01LogY) = N3.frac (25429408661) (1074082219115) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25429408661) (1074082219115))
  have hInt18 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25429408661 : Int) * (1416412237406822308061134355842061772975339768844279343505671422836689877507194321945001885400860010039570118829728704956188 : Int) * (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) = (-36018525617459435381097820105934781597796120857266455098046514982503514759652476380278253310273958996148791332485502314093200752744268 : Int) * 1074082219115 * 1416147551502615916265484438092085770745416787599442306802879828156896374198257251768538039105441630437741088288093330078125 := rfl
  have hBridge22 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0) = N3.frac (-36018525617459435381097820105934781597796120857266455098046514982503514759652476380278253310273958996148791332485502314093200752744268) (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36018525617459435381097820105934781597796120857266455098046514982503514759652476380278253310273958996148791332485502314093200752744268 : Int) * (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) = (-72037051234918870762195640211869563195592241714532910196093029965007029519304952760556506620547917992297582664971004628186401505488536 : Int) * 1 * 1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) = N3.frac (-72037051234918870762195640211869563195592241714532910196093029965007029519304952760556506620547917992297582664971004628186401505488536) (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2532140808925655957720296734386562048063094450669107813223828803148053704840098582902965342757195833735844209702895735473553513223268782507904156229248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25429408661 : Int) * (73119823395669451604016298624894816302917042635759816207240911970325734285721452254774414948410031472007726937774393754133521 : Int) * (2532140808925655957720296734386562048063094450669107813223828803148053704840098582902965342757195833735844209702895735473553513223268782507904156229248046875 : Int) = (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * 1074082219115 * 2357492530704061787181796395477482029318636376474140877598219138030678547120209379412639977912847504531556486628484759890879234298000859619140625 := rfl
  have hBridge32 : ((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) = N3.frac (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381) (2532140808925655957720296734386562048063094450669107813223828803148053704840098582902965342757195833735844209702895735473553513223268782507904156229248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1074082219115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25429408661 : Int) * (-25429408661 : Int) * (1153652613419002871383225 : Int) = (646654824848141812921 : Int) * 1074082219115 * 1074082219115 := rfl
  have hBridge37 : (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) = N3.frac (646654824848141812921) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082F01LogY ^ 2) = (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogY) := pow_two q11EdgeS000G002082F01LogY
  have hBridge39 : (q11EdgeS000G002082F01LogY ^ 2) = N3.frac (646654824848141812921) (1153652613419002871383225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153652613419002871383225 - (646654824848141812921 : Int) * 1) * (1153652613419002871383225 : Int) = (1153005958594154729570304 : Int) * 1 * 1153652613419002871383225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2)) = N3.frac (1153005958594154729570304) (1153652613419002871383225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2532140808925655957720296734386562048063094450669107813223828803148053704840098582902965342757195833735844209702895735473553513223268782507904156229248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153652613419002871383225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2530721472591441850428032168105505617605995066513712014364041216264685705256007476753123130884742439430040850716864313270274952500408269605018009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1153005958594154729570304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * 1153652613419002871383225 * (2530721472591441850428032168105505617605995066513712014364041216264685705256007476753123130884742439430040850716864313270274952500408269605018009600000000000 : Int) = (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * 2532140808925655957720296734386562048063094450669107813223828803148053704840098582902965342757195833735844209702895735473553513223268782507904156229248046875 * (1153005958594154729570304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))) = N3.frac (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381) (2530721472591441850428032168105505617605995066513712014364041216264685705256007476753123130884742439430040850716864313270274952500408269605018009600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2530721472591441850428032168105505617605995066513712014364041216264685705256007476753123130884742439430040850716864313270274952500408269605018009600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * (1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 : Int) = (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * 1 * 2530721472591441850428032168105505617605995066513712014364041216264685705256007476753123130884742439430040850716864313270274952500408269605018009600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2)))) = N3.frac (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381) (1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G002082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G002082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048652810455 : Int) * 549755813888 - (524326405227 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G002082F01LogUp - q11EdgeS000G002082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048652810454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524326405227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048652810454 : Int) = (1 : Int) * 1099511627776 * (524326405227 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082F01LogUp - q11EdgeS000G002082F01LogDown) / q11EdgeS000G002082F01LogDown) = N3.frac (1) (1048652810454) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (58459666016862306744887543083237179766698486036466747531809352095714239791413772712997144323437550350833943651559565636543351402759431027875916021760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72037051234918870762195640211869563195592241714532910196093029965007029519304952760556506620547917992297582664971004628186401505488536 : Int) * 1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 - (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * 1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375) * (58459666016862306744887543083237179766698486036466747531809352095714239791413772712997144323437550350833943651559565636543351402759431027875916021760000000000 : Int) = (-2768638310447129011118201656413024389485516553674903039669923545793816399954244760065427811137304734595944999379433479348692991291137201430354846367976133767 : Int) * 1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 * 1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) = N3.frac (-2768638310447129011118201656413024389485516553674903039669923545793816399954244760065427811137304734595944999379433479348692991291137201430354846367976133767) (58459666016862306744887543083237179766698486036466747531809352095714239791413772712997144323437550350833943651559565636543351402759431027875916021760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (58459666016862306744887543083237179766698486036466747531809352095714239791413772712997144323437550350833943651559565636543351402759431027875916021760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2768638310447129011118201656413024389485516553674903039669923545793816399954244760065427811137304734595944999379433479348692991291137201430354846367976133767 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 58459666016862306744887543083237179766698486036466747531809352095714239791413772712997144323437550350833943651559565636543351402759431027875916021760000000000) * (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 : Int) = (7779100214541479275773569097836234711656424839548830681984952872744837891867713081791929977483186965578948573591169264671214753849481835658475481118480225086906426741 : Int) * 58459666016862306744887543083237179766698486036466747531809352095714239791413772712997144323437550350833943651559565636543351402759431027875916021760000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogK : Rat) * L2.lo)) = N3.frac (7779100214541479275773569097836234711656424839548830681984952872744837891867713081791929977483186965578948573591169264671214753849481835658475481118480225086906426741) (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72037051234918870762195640211869563195592241714532910196093029965007029519304952760556506620547917992297582664971004628186401505488536 : Int) * 1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 + (1859393870348627182512292406637062631907402643566296938576180217771739802436509746601058486090305922493555870450363176595387263467825381 : Int) * 1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375) * (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 : Int) = (-13843191552235645054731968313964056189106903676508192262408397707641452814149028539716595266960856170050035976323446060551442144307618219564705316117745342813 : Int) * 1521058904712203456069950548746446321361152410940383606627251826699429117989961577945192595381663395892672676956290420402542676318359375 * 1265360736295720925214016084052752808802997533256856007182020608132342852628003738376561565442371219715020425358432156635137476250204134802509004800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) = N3.frac (-13843191552235645054731968313964056189106903676508192262408397707641452814149028539716595266960856170050035976323446060551442144307618219564705316117745342813) (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048652810454 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13843191552235645054731968313964056189106903676508192262408397707641452814149028539716595266960856170050035976323446060551442144307618219564705316117745342813 : Int) * 1048652810454 + (1 : Int) * 292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000) * (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 : Int) = (-13843191551956908062688085897498195483178232071325657614521016365938686927939735411881416163661820134739716832923367985946213763417719043030020848917745342813 : Int) * 292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 * 1048652810454 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogUp - q11EdgeS000G002082F01LogDown) / q11EdgeS000G002082F01LogDown)) = N3.frac (-13843191551956908062688085897498195483178232071325657614521016365938686927939735411881416163661820134739716832923367985946213763417719043030020848917745342813) (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13843191551956908062688085897498195483178232071325657614521016365938686927939735411881416163661820134739716832923367985946213763417719043030020848917745342813 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000) * (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 : Int) = (7779100214544201316731304602766939522194970753208143193500212355984679005368373974666539427559876213552580908068147296095178914650938459455864352319430654252722035339 : Int) * 292298330084311533724437715416185898833492430182333737659046760478571198957068863564985721617187751754169718257797828182716757013797155139379580108800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogUp - q11EdgeS000G002082F01LogDown) / q11EdgeS000G002082F01LogDown)) + ((q11EdgeS000G002082F01LogK : Rat) * L2.hi)) = N3.frac (7779100214544201316731304602766939522194970753208143193500212355984679005368373974666539427559876213552580908068147296095178914650938459455864352319430654252722035339) (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996420884219 : Int) * 2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 ≤ (7779100214541479275773569097836234711656424839548830681984952872744837891867713081791929977483186965578948573591169264671214753849481835658475481118480225086906426741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1942326023253889304832975655994712725547905628913579722708709058564510920863530933506317459860755123906987546050188759921857236119100017240724472571356330192604758016 rfl
  have hInt115 : (7779100214541479275773569097836234711656424839548830681984952872744837891867713081791929977483186965578948573591169264671214753849481835658475481118480225086906426741 : Int) * 1099511627776 < ((2996420884219 : Int)+1) * 2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912149856475715516694736408616477692747918884585773184117919461734035943951594687245496227807094014317326108811118155924986094093762825917279239428643669807395241983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogK : Rat) * L2.lo))) = N3.frac (2996420884219) 1099511627776 := root129_rdn_cert (2996420884219 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996420884221 : Int)-1) * 2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 < (7779100214544201316731304602766939522194970753208143193500212355984679005368373974666539427559876213552580908068147296095178914650938459455864352319430654252722035339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2080765827836991528533783909573819026915933352639925495940373458985992032395801626847306844598703593811674819543795461570399089230533366706935130963061954447685976063 rfl
  have hInt119 : (7779100214544201316731304602766939522194970753208143193500212355984679005368373974666539427559876213552580908068147296095178914650938459455864352319430654252722035339 : Int) * 1099511627776 ≤ (2996420884221 : Int) * 2854475879729604821527712064611190418295824513499352906826628520298546864815125620751813687667849138224313654861306915846843330212862843158003712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773710051892613292993928155037371391379891160859427410886255061312554832419323993904506843069145544412638835317511454276444240982329476451068581036938045552314023936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogUp - q11EdgeS000G002082F01LogDown) / q11EdgeS000G002082F01LogDown)) + ((q11EdgeS000G002082F01LogK : Rat) * L2.hi))) = N3.frac (2996420884221) 1099511627776 := root129_rup_cert (2996420884221 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082F01LogPositive.lo = N3.frac (2996420884219) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G002082F01LogPositive.hi = N3.frac (2996420884221) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996420884219 : Int) * 1099511627776 = (2996420884219 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogK : Rat) * L2.lo))) = q11EdgeS000G002082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996420884221 : Int) * 1099511627776 = (2996420884221 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082F01LogY * q11EdgeS000G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F01LogY) * q11EdgeS000G002082F01LogP6) / ((1 : Rat) - (q11EdgeS000G002082F01LogY ^ 2))))) + ((q11EdgeS000G002082F01LogUp - q11EdgeS000G002082F01LogDown) / q11EdgeS000G002082F01LogDown)) + ((q11EdgeS000G002082F01LogK : Rat) * L2.hi))) = q11EdgeS000G002082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082F01LogValue : QI := ⟨((2996420884219 : Rat) / 1099511627776), ((2996420884221 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F01LogValue_exact : logI q11EdgeS000G002082F01LogArgument = q11EdgeS000G002082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082F01LogArgument q11EdgeS000G002082F01LogK q11EdgeS000G002082F01LogPositive q11EdgeS000G002082F01LogValue q11EdgeS000G002082F01LogK_exact q11EdgeS000G002082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01LogArgument = N3.frac (23843779710612344169886087425023812716663641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (23843779710612344169886087425023812716663641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23843779710612344169886087425023812716663640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F01LogPositive.lo = N3.frac (2996420884219) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082F01LogPositive.hi = N3.frac (2996420884221) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082F01LogValue.lo = N3.frac (2996420884219) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082F01LogValue.hi = N3.frac (2996420884221) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2996420884219 : Int) * 1099511627776 = (2996420884219 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082F01LogPositive.lo = q11EdgeS000G002082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996420884221 : Int) * 1099511627776 = (2996420884221 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082F01LogPositive.hi = q11EdgeS000G002082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082F01AtanMagnitude : Rat := ((4883006203548992846629 : Rat) / 5488780775000000000)
def q11EdgeS000G002082F01AtanReduced : Rat := ((5488780775000000000 : Rat) / 4883006203548992846629)
def q11EdgeS000G002082F01AtanRatio : Rat := ((5488780775000000000 : Rat) / 4883006203548992846629)
def q11EdgeS000G002082F01AtanDown : Rat := ((1235914523 : Rat) / 1099511627776)
def q11EdgeS000G002082F01AtanUp : Rat := ((308978631 : Rat) / 274877906944)
def q11EdgeS000G002082F01AtanIndex : Nat := 0
theorem q11EdgeS000G002082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082F01AtanArgument = q11EdgeS000G002082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082F01AtanArgument = N3.frac (4883006203548992846629) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (4883006203548992846629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883006203548992846629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082F01AtanMagnitude = N3.frac (4883006203548992846629) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883006203548992846629 : Int) * 5488780775000000000 = (4883006203548992846629 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082F01AtanArgument = q11EdgeS000G002082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082F01AtanMagnitude = q11EdgeS000G002082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G002082F01AtanMagnitude = N3.frac (4883006203548992846629) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (4883006203548992846629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4877517422773992846628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (4883006203548992846629 : Int) = (5488780775000000000 : Int) * 1 * (4883006203548992846629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082F01AtanMagnitude) = N3.frac (5488780775000000000) (4883006203548992846629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082F01AtanReduced = N3.frac (5488780775000000000) (4883006203548992846629) := rfl
  have hInt14 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 4883006203548992846629 = (5488780775000000000 : Int) * 4883006203548992846629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082F01AtanMagnitude) = q11EdgeS000G002082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082F01AtanIndex_exact : atIdx q11EdgeS000G002082F01AtanReduced = q11EdgeS000G002082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G002082F01AtanReduced = N3.frac (5488780775000000000) (4883006203548992846629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4883006203548992846629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883006203548992846628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 4883006203548992846629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4839095957348992846628 rfl
  have hBridge13 : q11EdgeS000G002082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082F01AtanIndex]
theorem q11EdgeS000G002082F01AtanRatio_exact : (q11EdgeS000G002082F01AtanReduced - (q11EdgeS000G002082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082F01AtanReduced * ((q11EdgeS000G002082F01AtanIndex : Rat) / 4)) = q11EdgeS000G002082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G002082F01AtanReduced = N3.frac (5488780775000000000) (4883006203548992846629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 4883006203548992846629) * (4883006203548992846629 : Int) = (5488780775000000000 : Int) * 4883006203548992846629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082F01AtanReduced - ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (4883006203548992846629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4883006203548992846629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082F01AtanReduced * ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082F01AtanReduced * ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (4883006203548992846629 : Int) = (5488780775000000000 : Int) * 4883006203548992846629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F01AtanReduced - ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F01AtanReduced * ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (4883006203548992846629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082F01AtanRatio = N3.frac (5488780775000000000) (4883006203548992846629) := rfl
  have hInt35 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4883006203548992846629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 4883006203548992846629 = (5488780775000000000 : Int) * 4883006203548992846629 := rfl
  have hBridge38 : ((q11EdgeS000G002082F01AtanReduced - ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F01AtanReduced * ((q11EdgeS000G002082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082F01AtanDown_exact : rdn q11EdgeS000G002082F01AtanRatio = q11EdgeS000G002082F01AtanDown := by
  have hBridge1 : q11EdgeS000G002082F01AtanRatio = N3.frac (5488780775000000000) (4883006203548992846629) := rfl
  have hInt2 : 0 < (4883006203548992846629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1235914523 : Int) * 4883006203548992846629 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1560570405228107307033 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((1235914523 : Int)+1) * 4883006203548992846629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3322435798320885539595 rfl
  have hBridge5 : (rdn q11EdgeS000G002082F01AtanRatio) = N3.frac (1235914523) 1099511627776 := root129_rdn_cert (1235914523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1235914523 : Int) * 1099511627776 = (1235914523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082F01AtanRatio) = q11EdgeS000G002082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082F01AtanUp_exact : rup q11EdgeS000G002082F01AtanRatio = q11EdgeS000G002082F01AtanUp := by
  have hBridge1 : q11EdgeS000G002082F01AtanRatio = N3.frac (5488780775000000000) (4883006203548992846629) := rfl
  have hInt2 : 0 < (4883006203548992846629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1235914524 : Int)-1) * 4883006203548992846629 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560570405228107307032 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (1235914524 : Int) * 4883006203548992846629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3322435798320885539596 rfl
  have hBridge5 : (rup q11EdgeS000G002082F01AtanRatio) = N3.frac (1235914524) 1099511627776 := root129_rup_cert (1235914524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F01AtanUp = N3.frac (308978631) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1235914524 : Int) * 274877906944 = (308978631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082F01AtanRatio) = q11EdgeS000G002082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082F01AtanH0 : Rat := ((8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G002082F01AtanH1 : Rat := ((2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G002082F01AtanH2 : Rat := ((1224423910843912321332974337127798448497840770691957494498427443136939610413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G002082F01AtanH3 : Rat := ((144688519906497268279223559457238422909491443051599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G002082F01AtanH4 : Rat := ((13298170268398547460910175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G002082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F01AtanP1 : Rat := ((1527484708162317529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G002082F01AtanP2 : Rat := ((2333209533669720350802040044220665841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G002082F01AtanP3 : Rat := ((3563941883619029764631023012213911157842408638045826889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G002082F01AtanP4 : Rat := ((5443866728007273903319373402325205770559552347068616317698567421384237281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G002082F01AtanP5 : Rat := ((8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G002082F01AtanP6 : Rat := ((12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G002082F01AtanH6_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 6 0 = q11EdgeS000G002082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082F01AtanH5_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 5 1 = q11EdgeS000G002082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1527484708162317529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH6)) = q11EdgeS000G002082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F01AtanDown ^ 2) 5 0 q11EdgeS000G002082F01AtanH6 q11EdgeS000G002082F01AtanH5 q11EdgeS000G002082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6dc51bcf400d2fa : q11EdgeS000G002082F01AtanH4 = N3.frac (13298170268398547460910175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanH4_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 4 2 = q11EdgeS000G002082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH4 = N3.frac (13298170268398547460910175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6dc51bcf400d2fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1527484708162317529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1527484708162317529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH5) = N3.frac (-1527484708162317529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1527484708162317529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298170268398547460910175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH5)) = N3.frac (13298170268398547460910175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298170268398547460910175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298170268398547460910175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH5)) = q11EdgeS000G002082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F01AtanDown ^ 2) 4 1 q11EdgeS000G002082F01AtanH5 q11EdgeS000G002082F01AtanH4 q11EdgeS000G002082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_137ad897af60d062 : q11EdgeS000G002082F01AtanH3 = N3.frac (144688519906497268279223559457238422909491443051599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanH3_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 3 3 = q11EdgeS000G002082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH3 = N3.frac (144688519906497268279223559457238422909491443051599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_137ad897af60d062
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F01AtanH4 = N3.frac (13298170268398547460910175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6dc51bcf400d2fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1527484708162317529 : Int) * (13298170268398547460910175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20312751731517563034140239085148063696957575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH4) = N3.frac (-20312751731517563034140239085148063696957575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20312751731517563034140239085148063696957575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688519906497268279223559457238422909491443051599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH4)) = N3.frac (144688519906497268279223559457238422909491443051599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688519906497268279223559457238422909491443051599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688519906497268279223559457238422909491443051599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH4)) = q11EdgeS000G002082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F01AtanDown ^ 2) 3 2 q11EdgeS000G002082F01AtanH4 q11EdgeS000G002082F01AtanH3 q11EdgeS000G002082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c027871189d68c8d : q11EdgeS000G002082F01AtanH2 = N3.frac (1224423910843912321332974337127798448497840770691957494498427443136939610413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanH2_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 2 4 = q11EdgeS000G002082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH2 = N3.frac (1224423910843912321332974337127798448497840770691957494498427443136939610413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c027871189d68c8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F01AtanH3 = N3.frac (144688519906497268279223559457238422909491443051599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_137ad897af60d062
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1527484708162317529 : Int) * (144688519906497268279223559457238422909491443051599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-221009501603813650166177408816594121113968569288695969130871769178871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH3) = N3.frac (-221009501603813650166177408816594121113968569288695969130871769178871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-221009501603813650166177408816594121113968569288695969130871769178871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423910843912321332974337127798448497840770691957494498427443136939610413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH3)) = N3.frac (1224423910843912321332974337127798448497840770691957494498427443136939610413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423910843912321332974337127798448497840770691957494498427443136939610413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423910843912321332974337127798448497840770691957494498427443136939610413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH3)) = q11EdgeS000G002082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F01AtanDown ^ 2) 2 3 q11EdgeS000G002082F01AtanH3 q11EdgeS000G002082F01AtanH2 q11EdgeS000G002082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5cc6fea79880ed4 : q11EdgeS000G002082F01AtanH1 = N3.frac (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanH1_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 1 5 = q11EdgeS000G002082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH1 = N3.frac (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5cc6fea79880ed4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F01AtanH2 = N3.frac (1224423910843912321332974337127798448497840770691957494498427443136939610413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c027871189d68c8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1527484708162317529 : Int) * (1224423910843912321332974337127798448497840770691957494498427443136939610413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1870288800122376909385600628810571152409574549621102927166516210119230641781111110588460829477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH2) = N3.frac (-1870288800122376909385600628810571152409574549621102927166516210119230641781111110588460829477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1870288800122376909385600628810571152409574549621102927166516210119230641781111110588460829477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH2)) = N3.frac (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH2)) = q11EdgeS000G002082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F01AtanDown ^ 2) 1 4 q11EdgeS000G002082F01AtanH2 q11EdgeS000G002082F01AtanH1 q11EdgeS000G002082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2403c6acfb4cbde3 : q11EdgeS000G002082F01AtanH0 = N3.frac (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanH0_exact : hsum (-q11EdgeS000G002082F01AtanDown ^ 2) 0 6 = q11EdgeS000G002082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge8 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (-1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F01AtanH0 = N3.frac (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2403c6acfb4cbde3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F01AtanH1 = N3.frac (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5cc6fea79880ed4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1527484708162317529 : Int) * (2467063156199851022789340685025203881794971313747384328185905890518453664045998054165410621950915803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3768401245165935424590178249965531991556516669861967564576183783258521460412331363984362974061730625103466336430010787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH1) = N3.frac (-3768401245165935424590178249965531991556516669861967564576183783258521460412331363984362974061730625103466336430010787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3768401245165935424590178249965531991556516669861967564576183783258521460412331363984362974061730625103466336430010787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH1)) = N3.frac (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F01AtanDown ^ 2)) * q11EdgeS000G002082F01AtanH1)) = q11EdgeS000G002082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F01AtanDown ^ 2) 0 5 q11EdgeS000G002082F01AtanH1 q11EdgeS000G002082F01AtanH0 q11EdgeS000G002082F01AtanH1_exact hBridge33
theorem q11EdgeS000G002082F01AtanP0_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8393eec1b8c452f0 : q11EdgeS000G002082F01AtanP1 = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanP1_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP1 = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8393eec1b8c452f0
  have hBridge2 : q11EdgeS000G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge10 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1527484708162317529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01AtanP0 * (q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1527484708162317529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1527484708162317529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F01AtanP0 * (q11EdgeS000G002082F01AtanDown ^ 2)) = q11EdgeS000G002082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01AtanDown ^ 2) 0 q11EdgeS000G002082F01AtanP0 q11EdgeS000G002082F01AtanP1 q11EdgeS000G002082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9710c23a7e8d1710 : q11EdgeS000G002082F01AtanP2 = N3.frac (2333209533669720350802040044220665841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanP2_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP2 = N3.frac (2333209533669720350802040044220665841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9710c23a7e8d1710
  have hBridge2 : q11EdgeS000G002082F01AtanP1 = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8393eec1b8c452f0
  have hBridge3 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge10 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1527484708162317529 : Int) * (1527484708162317529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2333209533669720350802040044220665841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01AtanP1 * (q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (2333209533669720350802040044220665841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2333209533669720350802040044220665841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2333209533669720350802040044220665841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F01AtanP1 * (q11EdgeS000G002082F01AtanDown ^ 2)) = q11EdgeS000G002082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01AtanDown ^ 2) 1 q11EdgeS000G002082F01AtanP1 q11EdgeS000G002082F01AtanP2 q11EdgeS000G002082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb71587aabdc7205 : q11EdgeS000G002082F01AtanP3 = N3.frac (3563941883619029764631023012213911157842408638045826889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanP3_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP3 = N3.frac (3563941883619029764631023012213911157842408638045826889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb71587aabdc7205
  have hBridge2 : q11EdgeS000G002082F01AtanP2 = N3.frac (2333209533669720350802040044220665841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9710c23a7e8d1710
  have hBridge3 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge10 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2333209533669720350802040044220665841 : Int) * (1527484708162317529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3563941883619029764631023012213911157842408638045826889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01AtanP2 * (q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (3563941883619029764631023012213911157842408638045826889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3563941883619029764631023012213911157842408638045826889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3563941883619029764631023012213911157842408638045826889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F01AtanP2 * (q11EdgeS000G002082F01AtanDown ^ 2)) = q11EdgeS000G002082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01AtanDown ^ 2) 2 q11EdgeS000G002082F01AtanP2 q11EdgeS000G002082F01AtanP3 q11EdgeS000G002082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e239163affeefd96 : q11EdgeS000G002082F01AtanP4 = N3.frac (5443866728007273903319373402325205770559552347068616317698567421384237281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanP4_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP4 = N3.frac (5443866728007273903319373402325205770559552347068616317698567421384237281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e239163affeefd96
  have hBridge2 : q11EdgeS000G002082F01AtanP3 = N3.frac (3563941883619029764631023012213911157842408638045826889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb71587aabdc7205
  have hBridge3 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge10 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3563941883619029764631023012213911157842408638045826889 : Int) * (1527484708162317529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5443866728007273903319373402325205770559552347068616317698567421384237281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01AtanP3 * (q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (5443866728007273903319373402325205770559552347068616317698567421384237281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5443866728007273903319373402325205770559552347068616317698567421384237281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5443866728007273903319373402325205770559552347068616317698567421384237281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F01AtanP3 * (q11EdgeS000G002082F01AtanDown ^ 2)) = q11EdgeS000G002082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01AtanDown ^ 2) 3 q11EdgeS000G002082F01AtanP3 q11EdgeS000G002082F01AtanP4 q11EdgeS000G002082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c19d5c0802e6102 : q11EdgeS000G002082F01AtanP5 = N3.frac (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanP5_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP5 = N3.frac (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c19d5c0802e6102
  have hBridge2 : q11EdgeS000G002082F01AtanP4 = N3.frac (5443866728007273903319373402325205770559552347068616317698567421384237281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e239163affeefd96
  have hBridge3 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge10 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5443866728007273903319373402325205770559552347068616317698567421384237281 : Int) * (1527484708162317529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01AtanP4 * (q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F01AtanP4 * (q11EdgeS000G002082F01AtanDown ^ 2)) = q11EdgeS000G002082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01AtanDown ^ 2) 4 q11EdgeS000G002082F01AtanP4 q11EdgeS000G002082F01AtanP5 q11EdgeS000G002082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_414e912bbff4d74b : q11EdgeS000G002082F01AtanP6 = N3.frac (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanP6_exact : (q11EdgeS000G002082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G002082F01AtanP6 = N3.frac (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_414e912bbff4d74b
  have hBridge2 : q11EdgeS000G002082F01AtanP5 = N3.frac (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c19d5c0802e6102
  have hBridge3 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1235914523 : Int) * (1235914523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1527484708162317529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F01AtanDown ^ 2) = (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanDown) := pow_two q11EdgeS000G002082F01AtanDown
  have hBridge10 : (q11EdgeS000G002082F01AtanDown ^ 2) = N3.frac (1527484708162317529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8315423180304741195583269106206669045976823068566587536326159683809325069649990103001598649 : Int) * (1527484708162317529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F01AtanP5 * (q11EdgeS000G002082F01AtanDown ^ 2)) = N3.frac (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F01AtanP5 * (q11EdgeS000G002082F01AtanDown ^ 2)) = q11EdgeS000G002082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F01AtanDown ^ 2) 5 q11EdgeS000G002082F01AtanP5 q11EdgeS000G002082F01AtanP6 q11EdgeS000G002082F01AtanP5_exact hBridge19
def q11EdgeS000G002082F01AtanSeries : QI := ⟨((173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Rat) / (45045 * 2 ^ 520)), ((173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G002082F01AtanShifted : QI := ⟨((173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Rat) / (45045 * 2 ^ 520)), ((173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G002082F01AtanPositive : QI := ⟨((4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G002082F01AtanValue : QI := ⟨((1725872912175 : Rat) / 1099511627776), ((1725872912177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0223eab1bc959359 : q11EdgeS000G002082F01AtanSeries.lo = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be9cd8dcf6c7831f : q11EdgeS000G002082F01AtanSeries.hi = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanSeries_exact : atser q11EdgeS000G002082F01AtanRatio = q11EdgeS000G002082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082F01AtanRatio q11EdgeS000G002082F01AtanDown q11EdgeS000G002082F01AtanUp q11EdgeS000G002082F01AtanH0 q11EdgeS000G002082F01AtanP6 q11EdgeS000G002082F01AtanSeries
    q11EdgeS000G002082F01AtanDown_exact q11EdgeS000G002082F01AtanUp_exact q11EdgeS000G002082F01AtanH0_exact q11EdgeS000G002082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01AtanDown = N3.frac (1235914523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082F01AtanUp = N3.frac (308978631) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G002082F01AtanH0 = N3.frac (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2403c6acfb4cbde3
  have hBridge7 : q11EdgeS000G002082F01AtanP6 = N3.frac (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_414e912bbff4d74b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1235914523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1235914523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1235914523 : Int) * (8947492059169893097222335340812186179020439015636589609990670094229560751766894327060357164752703524194779387419233634537053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (11058335380355246203214535207685935514031238493261085189178375063960092629019502609420207317484969989065609725692474338454418184320719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanH0) = N3.frac (11058335380355246203214535207685935514031238493261085189178375063960092629019502609420207317484969989065609725692474338454418184320719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1235914523 : Int) * (12701681749813957899367467758231096810408051242520843253241529478243519209626745747149626124294634467755418321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) = N3.frac (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) / (13 : Rat)) = N3.frac (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((11058335380355246203214535207685935514031238493261085189178375063960092629019502609420207317484969989065609725692474338454418184320719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanH0) - ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) / (13 : Rat))) = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((11058335380355246203214535207685935514031238493261085189178375063960092629019502609420207317484969989065609725692474338454418184320719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15698192941119123115938825916132065338202288086759705306887773108893777921807176478130708781035941869675296714864175883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (173793193122502434983055115310608430383289435318605959105024772941141547624067200067642635076510586480335336567378546718097950221762550031351232432235032221667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanH0) + ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) / (13 : Rat))) = N3.frac (173793193122502434983055115310608430383289435318605959105024772941141547624067200067642635076510586480335336567378546718097950221762550031351232432235032221667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((308978631 : Int) * 1099511627776 - (1235914523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G002082F01AtanUp - q11EdgeS000G002082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((173793193122502434983055115310608430383289435318605959105024772941141547624067200067642635076510586480335336567378546718097950221762550031351232432235032221667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanH0) + ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F01AtanUp - q11EdgeS000G002082F01AtanDown)) = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082F01AtanSeries.lo = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0223eab1bc959359
  have hBridge52 : q11EdgeS000G002082F01AtanSeries.hi = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be9cd8dcf6c7831f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanH0) - ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) / (13 : Rat))) = q11EdgeS000G002082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanH0) + ((q11EdgeS000G002082F01AtanDown * q11EdgeS000G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F01AtanUp - q11EdgeS000G002082F01AtanDown)) = q11EdgeS000G002082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7f57fb7ae70dd18 : q11EdgeS000G002082F01AtanShifted.lo = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f99ecf16ce1a77a : q11EdgeS000G002082F01AtanShifted.hi = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanShifted_exact : atanS q11EdgeS000G002082F01AtanReduced = q11EdgeS000G002082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082F01AtanReduced q11EdgeS000G002082F01AtanRatio q11EdgeS000G002082F01AtanIndex q11EdgeS000G002082F01AtanSeries q11EdgeS000G002082F01AtanShifted
    q11EdgeS000G002082F01AtanIndex_exact q11EdgeS000G002082F01AtanRatio_exact q11EdgeS000G002082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01AtanSeries.lo = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0223eab1bc959359
  have hBridge5 : q11EdgeS000G002082F01AtanSeries.hi = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be9cd8dcf6c7831f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082F01AtanSeries.lo) = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082F01AtanSeries.hi) = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082F01AtanShifted.lo = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7f57fb7ae70dd18
  have hBridge17 : q11EdgeS000G002082F01AtanShifted.hi = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f99ecf16ce1a77a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082F01AtanSeries.lo) = q11EdgeS000G002082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082F01AtanSeries.hi) = q11EdgeS000G002082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_105a6e99dbc511b8 : q11EdgeS000G002082F01AtanPositive.lo = N3.frac (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78a66beca2f939ba : q11EdgeS000G002082F01AtanPositive.hi = N3.frac (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F01AtanPositive_exact : atanP q11EdgeS000G002082F01AtanMagnitude = q11EdgeS000G002082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082F01AtanMagnitude q11EdgeS000G002082F01AtanReduced q11EdgeS000G002082F01AtanShifted q11EdgeS000G002082F01AtanPositive
    q11EdgeS000G002082F01AtanReduced_exact q11EdgeS000G002082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01AtanMagnitude = N3.frac (4883006203548992846629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (4883006203548992846629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4877517422773992846628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082F01AtanShifted.lo = N3.frac (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7f57fb7ae70dd18
  have hBridge24 : q11EdgeS000G002082F01AtanShifted.hi = N3.frac (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f99ecf16ce1a77a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (173793193263121598432038985373192477599322611561051562441368398431592272870392070042778977434829774892830332408272950830461711550088004095824773243856873199587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F01AtanShifted.hi) = N3.frac (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (173793193122502434983055115310608430274500958236650435911568709342346334830325343626397877299778318835701455569254813724652138369183472874501426198226293352477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F01AtanShifted.lo) = N3.frac (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082F01AtanPositive.lo = N3.frac (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_105a6e99dbc511b8
  have hBridge46 : q11EdgeS000G002082F01AtanPositive.hi = N3.frac (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a66beca2f939ba
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F01AtanShifted.hi) = q11EdgeS000G002082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F01AtanShifted.lo) = q11EdgeS000G002082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082F01AtanValue_exact : atanI q11EdgeS000G002082F01AtanArgument = q11EdgeS000G002082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082F01AtanArgument q11EdgeS000G002082F01AtanMagnitude q11EdgeS000G002082F01AtanPositive q11EdgeS000G002082F01AtanValue
    q11EdgeS000G002082F01AtanMagnitude_exact q11EdgeS000G002082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01AtanArgument = N3.frac (4883006203548992846629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (4883006203548992846629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883006203548992846629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F01AtanPositive.lo = N3.frac (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_105a6e99dbc511b8
  have hBridge10 : q11EdgeS000G002082F01AtanPositive.hi = N3.frac (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78a66beca2f939ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1725872912175 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1021518974551850159068860921537983410780613524728434961071676434449298404079920869560547075280976069272470568490147026133315985922701948010297595294414157760112748749737951232 rfl
  have hInt13 : (4628959753596474050331140833548597107813511787633014424537582855440122027927272513023651827329993076702730294467296125648737781271914528134158471580860606451080349577532718057 : Int) * 1099511627776 < ((1725872912175 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1927478624101784051626021676334000665451359294551762107773820759068508533101050436933790950895430985904763245240371841838887840499486202591446075210854680639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G002082F01AtanPositive.lo) = N3.frac (1725872912175) 1099511627776 := root129_rdn_cert (1725872912175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1725872912177 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1021518990764135909084723408915499699971589645113303203467868994499394402738632037878217050317463413746223490262310731874871051765114104000515801023720711865878453218101428223 rfl
  have hInt17 : (4628959753599156148037402390108427627181744914408011268261062202131761621403672902556006431705363483773401006449508310329260515991142846717590263781316246679322336667852030999 : Int) * 1099511627776 ≤ (1725872912177 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1927478607889498301610159188956484376260383174166893865377628199018412534442339268616120975858943641431010323468208136097332774657074046601227869481548126534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G002082F01AtanPositive.hi) = N3.frac (1725872912177) 1099511627776 := root129_rup_cert (1725872912177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082F01AtanValue.lo = N3.frac (1725872912175) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082F01AtanValue.hi = N3.frac (1725872912177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725872912175 : Int) * 1099511627776 = (1725872912175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082F01AtanPositive.lo) = q11EdgeS000G002082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725872912177 : Int) * 1099511627776 = (1725872912177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082F01AtanPositive.hi) = q11EdgeS000G002082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082F01 : EV := ⟨⟨((1565051623179 : Rat) / 1099511627776), ((97815726449 : Rat) / 68719476736)⟩, ⟨((2996420884219 : Rat) / 2199023255552), ((2996420884221 : Rat) / 2199023255552)⟩, ⟨((1725872912175 : Rat) / 1099511627776), ((1725872912177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082F01AtU_exact : edge q11EdgeS000G002082F01U q11EdgeS000G002082Y = q11EdgeS000G002082F01 := by
  refine q11Edge082_exact q11EdgeS000G002082F01U q11EdgeS000G002082Y q11EdgeS000G002082F01LogArgument q11EdgeS000G002082F01AtanArgument q11EdgeS000G002082F01LogValue q11EdgeS000G002082F01AtanValue q11EdgeS000G002082F01
    q11EdgeS000G002082F01LogArgument_exact q11EdgeS000G002082F01AtanArgument_exact q11EdgeS000G002082F01LogValue_exact q11EdgeS000G002082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F01U = N3.frac (4883006203548992846629) (1250004595902350605000) := rfl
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
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (4883006203548992846629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4883006203548992846629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082F01LogValue.lo = N3.frac (2996420884219) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082F01LogValue.hi = N3.frac (2996420884221) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2996420884219 : Int) * (2199023255552 : Int) = (2996420884219 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) = N3.frac (2996420884219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996420884221 : Int) * (2199023255552 : Int) = (2996420884221 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) = N3.frac (2996420884221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082F01AtanValue.lo = N3.frac (1725872912175) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082F01AtanValue.hi = N3.frac (1725872912177) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2996420884219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797397628667 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) - (1 : Rat)) = N3.frac (797397628667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4883006203548992846629 : Int) * (797397628667 : Int) * (2748789175936149226496416808960000 : Int) = (3893697567476217215458110624713543 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) - (1 : Rat))) = N3.frac (3893697567476217215458110624713543) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1725872912175 : Int) * (4294983087400233166400651264 : Int) = (29602931438873135736328125 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.lo) = N3.frac (29602931438873135736328125) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3893697567476217215458110624713543 : Int) * 4294983087400233166400651264 + (29602931438873135736328125 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (3912643443597096022329360624713543 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.lo)) = N3.frac (3912643443597096022329360624713543) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996420884221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (797397628669 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) - (1 : Rat)) = N3.frac (797397628669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4883006203548992846629 : Int) * (797397628669 : Int) * (2748789175936149226496416808960000 : Int) = (3893697567485983227865208610406801 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) - (1 : Rat))) = N3.frac (3893697567485983227865208610406801) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1725872912177 : Int) * (4294983087400233166400651264 : Int) = (29602931438907440616171875 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.hi) = N3.frac (29602931438907440616171875) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3893697567485983227865208610406801 : Int) * 4294983087400233166400651264 + (29602931438907440616171875 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (3912643443606883989859558610406801 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.hi)) = N3.frac (3912643443606883989859558610406801) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1565051623179 : Int) * 2748789175936149226496416808960000 ≤ (3912643443597096022329360624713543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800938426947701585920366758330368 rfl
  have hInt80 : (3912643443597096022329360624713543 : Int) * 1099511627776 < ((1565051623179 : Int)+1) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1947850748988447640576050050629631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.lo))) = N3.frac (1565051623179) 1099511627776 := root129_rdn_cert (1565051623179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1565051623184 : Int)-1) * 2748789175936149226496416808960000 < (3912643443606883989859558610406801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567765834949726365085162931224575 rfl
  have hInt84 : (3912643443606883989859558610406801 : Int) * 1099511627776 ≤ (1565051623184 : Int) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2181023340986422861411253877735424 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.hi))) = N3.frac (1565051623184) 1099511627776 := root129_rup_cert (1565051623184 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082F01.g.lo = N3.frac (1565051623179) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1565051623179 : Int) * 1099511627776 = (1565051623179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.lo))) = q11EdgeS000G002082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082F01.g.hi = N3.frac (97815726449) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1565051623184 : Int) * 68719476736 = (97815726449 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F01AtanValue.hi))) = q11EdgeS000G002082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082F01.l.lo = N3.frac (2996420884219) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2996420884219 : Int) * 2199023255552 = (2996420884219 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.lo) = q11EdgeS000G002082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082F01.l.hi = N3.frac (2996420884221) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996420884221 : Int) * 2199023255552 = (2996420884221 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F01LogValue.hi) = q11EdgeS000G002082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082F01.a.lo = N3.frac (1725872912175) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725872912175 : Int) * 1099511627776 = (1725872912175 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082F01AtanValue.lo = q11EdgeS000G002082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082F01.a.hi = N3.frac (1725872912177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725872912177 : Int) * 1099511627776 = (1725872912177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082F01AtanValue.hi = q11EdgeS000G002082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082F01_exact : edge (q11EdgeS000G002082X + frequencyEdge 1) q11EdgeS000G002082Y = q11EdgeS000G002082F01 := by
  rw [q11EdgeS000G002082F01U_exact]
  exact q11EdgeS000G002082F01AtU_exact

end Li2Lean.P0.Q11Data
end
