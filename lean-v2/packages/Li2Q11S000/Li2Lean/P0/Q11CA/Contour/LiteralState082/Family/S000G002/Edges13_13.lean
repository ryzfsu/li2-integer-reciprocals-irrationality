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
def q11EdgeS000G002082F04U : Rat := ((8633019991256044661629 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082F04LogArgument : Rat := ((74529064296140913455530159119426709104933641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082F04AtanArgument : Rat := ((8633019991256044661629 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082F04U_exact : q11EdgeS000G002082X + frequencyEdge 4 = q11EdgeS000G002082F04U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 2 + (9 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (8633019991256044661629 : Int) * 1250004595902350605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G002082X + frequencyEdge 4) = N3.frac (8633019991256044661629) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082F04U = N3.frac (8633019991256044661629) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8633019991256044661629 : Int) * 1250004595902350605000 = (8633019991256044661629 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X + frequencyEdge 4) = q11EdgeS000G002082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082F04LogArgument_exact : q11EdgeS000G002082F04U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082F04LogArgument := by
  have hBridge1 : q11EdgeS000G002082F04U = N3.frac (8633019991256044661629) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8633019991256044661629 : Int) * (8633019991256044661629 : Int) * (1562511489776998830916296564343866025000000 : Int) = (74529034169426517445929534119426709104933641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082F04U * q11EdgeS000G002082F04U) = N3.frac (74529034169426517445929534119426709104933641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04U ^ 2) = (q11EdgeS000G002082F04U * q11EdgeS000G002082F04U) := pow_two q11EdgeS000G002082F04U
  have hBridge8 : (q11EdgeS000G002082F04U ^ 2) = N3.frac (74529034169426517445929534119426709104933641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74529034169426517445929534119426709104933641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (74529064296140913455530159119426709104933641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082F04U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (74529064296140913455530159119426709104933641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082F04LogArgument = N3.frac (74529064296140913455530159119426709104933641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74529064296140913455530159119426709104933641 : Int) * 1562511489776998830916296564343866025000000 = (74529064296140913455530159119426709104933641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082F04U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082F04AtanArgument_exact : q11EdgeS000G002082F04U / q11EdgeS000G002082Y = q11EdgeS000G002082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G002082F04U = N3.frac (8633019991256044661629) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8633019991256044661629 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (8633019991256044661629 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082F04U / q11EdgeS000G002082Y) = N3.frac (8633019991256044661629) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082F04AtanArgument = N3.frac (8633019991256044661629) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8633019991256044661629 : Int) * 5488780775000000000 = (8633019991256044661629 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082F04U / q11EdgeS000G002082Y) = q11EdgeS000G002082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082F04LogK : Int := 6
def q11EdgeS000G002082F04LogDown : Rat := ((204862425555 : Rat) / 274877906944)
def q11EdgeS000G002082F04LogUp : Rat := ((819449702221 : Rat) / 1099511627776)
def q11EdgeS000G002082F04LogY : Rat := ((-70015481389 : Rat) / 479740332499)
theorem q11EdgeS000G002082F04LogK_exact : logRed q11EdgeS000G002082F04LogArgument = q11EdgeS000G002082F04LogK := by
  have hBridge1 : q11EdgeS000G002082F04LogArgument = N3.frac (74529064296140913455530159119426709104933641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-768421110783229336791447066383054645068039 : Int) * 74529064296140913455530159119426709104933641 + (36652342556693029037543209401329553325450281 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082F04LogArgument.num = (74529064296140913455530159119426709104933641 : Int) ∧ q11EdgeS000G002082F04LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-768421110783229336791447066383054645068039) (36652342556693029037543209401329553325450281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74529064296140913455530159119426709104933641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74529064296140913455530159119426709104933641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74529064296140913455530159119426709104933641 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50000367672863962589321490059003712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74529064296140913455530159119426709104933641 : Int) * 1 * (50000367672863962589321490059003712800000000 : Int) = (74529064296140913455530159119426709104933641 : Int) * 1562511489776998830916296564343866025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082F04LogArgument / pow2z (5 : Int)) = N3.frac (74529064296140913455530159119426709104933641) (50000367672863962589321490059003712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (50000367672863962589321490059003712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000367672863962589321490059003712799999999 rfl
  have hInt41 : (4 : Int) * 50000367672863962589321490059003712800000000 < (74529064296140913455530159119426709104933641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23585722196966890009304517122265276114800922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G002082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74529064296140913455530159119426709104933641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G002082F04LogDown_exact : rdn (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK) = q11EdgeS000G002082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogArgument = N3.frac (74529064296140913455530159119426709104933641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100000735345727925178642980118007425600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74529064296140913455530159119426709104933641 : Int) * 1 * (100000735345727925178642980118007425600000000 : Int) = (74529064296140913455530159119426709104933641 : Int) * 1562511489776998830916296564343866025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK) = N3.frac (74529064296140913455530159119426709104933641) (100000735345727925178642980118007425600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000735345727925178642980118007425600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819449702220 : Int) * 100000735345727925178642980118007425600000000 ≤ (74529064296140913455530159119426709104933641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34282431784075881066586344227622776372412416 rfl
  have hInt18 : (74529064296140913455530159119426709104933641 : Int) * 1099511627776 < ((819449702220 : Int)+1) * 100000735345727925178642980118007425600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65718303561652044112056635890384649227587583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK)) = N3.frac (819449702220) 1099511627776 := root129_rdn_cert (819449702220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F04LogDown = N3.frac (204862425555) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819449702220 : Int) * 274877906944 = (204862425555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK)) = q11EdgeS000G002082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F04LogUp_exact : rup (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK) = q11EdgeS000G002082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogArgument = N3.frac (74529064296140913455530159119426709104933641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100000735345727925178642980118007425600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74529064296140913455530159119426709104933641 : Int) * 1 * (100000735345727925178642980118007425600000000 : Int) = (74529064296140913455530159119426709104933641 : Int) * 1562511489776998830916296564343866025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK) = N3.frac (74529064296140913455530159119426709104933641) (100000735345727925178642980118007425600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100000735345727925178642980118007425600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819449702221 : Int)-1) * 100000735345727925178642980118007425600000000 < (74529064296140913455530159119426709104933641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34282431784075881066586344227622776372412415 rfl
  have hInt18 : (74529064296140913455530159119426709104933641 : Int) * 1099511627776 ≤ (819449702221 : Int) * 100000735345727925178642980118007425600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65718303561652044112056635890384649227587584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK)) = N3.frac (819449702221) 1099511627776 := root129_rup_cert (819449702221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F04LogUp = N3.frac (819449702221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819449702221 : Int) * 1099511627776 = (819449702221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082F04LogArgument / pow2z q11EdgeS000G002082F04LogK)) = q11EdgeS000G002082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F04LogY_exact : logCoordinate q11EdgeS000G002082F04LogDown = q11EdgeS000G002082F04LogY := by
  have hBridge1 : q11EdgeS000G002082F04LogDown = N3.frac (204862425555) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204862425555 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70015481389 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082F04LogDown - (1 : Rat)) = N3.frac (-70015481389) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204862425555 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479740332499 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082F04LogDown + (1 : Rat)) = N3.frac (479740332499) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70015481389 : Int) * 274877906944 * (479740332499 : Int) = (-70015481389 : Int) * 274877906944 * (479740332499 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082F04LogDown - (1 : Rat)) / (q11EdgeS000G002082F04LogDown + (1 : Rat))) = N3.frac (-70015481389) (479740332499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082F04LogDown = ((q11EdgeS000G002082F04LogDown - (1 : Rat)) / (q11EdgeS000G002082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082F04LogDown = N3.frac (-70015481389) (479740332499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt23 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70015481389 : Int) * 479740332499 = (-70015481389 : Int) * 479740332499 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082F04LogDown = q11EdgeS000G002082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082F04LogH0 : Rat := ((321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404 : Rat) / 319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495)
def q11EdgeS000G002082F04LogH1 : Rat := ((468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629 : Rat) / 1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495)
def q11EdgeS000G002082F04LogH2 : Rat := ((1225575114259578630036278365658393437236224898430735004145575486781671584 : Rat) / 6034518036990142261995098119881115043339389628242212254583054176368725495)
def q11EdgeS000G002082F04LogH3 : Rat := ((5332357348238916545947085718179181989133997778399 : Rat) / 36707783517184730608805432387909246466902685810693)
def q11EdgeS000G002082F04LogH4 : Rat := ((2575778161595962479758900 : Rat) / 22784927875998856482915099)
def q11EdgeS000G002082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F04LogP1 : Rat := ((4902167634133405369321 : Rat) / 230150786626251075585001)
def q11EdgeS000G002082F04LogP2 : Rat := ((24031247513145108923392242505591672408001041 : Rat) / 52969384584682150950657189592942635594376170001)
def q11EdgeS000G002082F04LogP3 : Rat := ((117805203766788839959393522755780475306038397293718418269957463161 : Rat) / 12190945529273014670697167918951747562301797228772145968854654901755001)
def q11EdgeS000G002082F04LogP4 : Rat := ((577500857038042982077788927071633588000807787970302594445035182967285160325953457083681 : Rat) / 2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001)
def q11EdgeS000G002082F04LogP5 : Rat := ((2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601 : Rat) / 645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001)
def q11EdgeS000G002082F04LogP6 : Rat := ((13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921 : Rat) / 148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001)
theorem q11EdgeS000G002082F04LogH6_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 6 0 = q11EdgeS000G002082F04LogH6 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082F04LogH5_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 5 1 = q11EdgeS000G002082F04LogH5 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902167634133405369321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230150786626251075585001 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH6)) = q11EdgeS000G002082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 5 0 q11EdgeS000G002082F04LogH6 q11EdgeS000G002082F04LogH5 q11EdgeS000G002082F04LogH6_exact hBridge32
theorem q11EdgeS000G002082F04LogH4_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 4 2 = q11EdgeS000G002082F04LogH4 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH4 = N3.frac (2575778161595962479758900) (22784927875998856482915099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2531658652888761831435011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902167634133405369321 : Int) * (1 : Int) * (2531658652888761831435011 : Int) = (4902167634133405369321 : Int) * 230150786626251075585001 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH5) = N3.frac (4902167634133405369321) (2531658652888761831435011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2531658652888761831435011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22784927875998856482915099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2531658652888761831435011 + (4902167634133405369321 : Int) * 9) * (22784927875998856482915099 : Int) = (2575778161595962479758900 : Int) * 9 * 2531658652888761831435011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH5)) = N3.frac (2575778161595962479758900) (22784927875998856482915099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22784927875998856482915099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22784927875998856482915099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2575778161595962479758900 : Int) * 22784927875998856482915099 = (2575778161595962479758900 : Int) * 22784927875998856482915099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH5)) = q11EdgeS000G002082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 4 1 q11EdgeS000G002082F04LogH5 q11EdgeS000G002082F04LogH4 q11EdgeS000G002082F04LogH5_exact hBridge32
theorem q11EdgeS000G002082F04LogH3_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 3 3 = q11EdgeS000G002082F04LogH3 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH3 = N3.frac (5332357348238916545947085718179181989133997778399) (36707783517184730608805432387909246466902685810693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F04LogH4 = N3.frac (2575778161595962479758900) (22784927875998856482915099) := rfl
  have hInt19 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22784927875998856482915099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5243969073883532944115061769701320923843240830099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902167634133405369321 : Int) * (2575778161595962479758900 : Int) * (5243969073883532944115061769701320923843240830099 : Int) = (12626896336483371690289135496837295041536706900 : Int) * 230150786626251075585001 * 22784927875998856482915099 := rfl
  have hBridge23 : ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH4) = N3.frac (12626896336483371690289135496837295041536706900) (5243969073883532944115061769701320923843240830099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5243969073883532944115061769701320923843240830099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36707783517184730608805432387909246466902685810693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5243969073883532944115061769701320923843240830099 + (12626896336483371690289135496837295041536706900 : Int) * 7) * (36707783517184730608805432387909246466902685810693 : Int) = (5332357348238916545947085718179181989133997778399 : Int) * 7 * 5243969073883532944115061769701320923843240830099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH4)) = N3.frac (5332357348238916545947085718179181989133997778399) (36707783517184730608805432387909246466902685810693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36707783517184730608805432387909246466902685810693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36707783517184730608805432387909246466902685810693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5332357348238916545947085718179181989133997778399 : Int) * 36707783517184730608805432387909246466902685810693 = (5332357348238916545947085718179181989133997778399 : Int) * 36707783517184730608805432387909246466902685810693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH4)) = q11EdgeS000G002082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 3 2 q11EdgeS000G002082F04LogH4 q11EdgeS000G002082F04LogH3 q11EdgeS000G002082F04LogH4_exact hBridge32
theorem q11EdgeS000G002082F04LogH2_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 2 4 = q11EdgeS000G002082F04LogH2 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH2 = N3.frac (1225575114259578630036278365658393437236224898430735004145575486781671584) (6034518036990142261995098119881115043339389628242212254583054176368725495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F04LogH3 = N3.frac (5332357348238916545947085718179181989133997778399) (36707783517184730608805432387909246466902685810693) := rfl
  have hInt19 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36707783517184730608805432387909246466902685810693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206903607398028452399019623976223008667877925648442450916610835273745099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902167634133405369321 : Int) * (5332357348238916545947085718179181989133997778399 : Int) * (1206903607398028452399019623976223008667877925648442450916610835273745099 : Int) = (3734301372310035527451748336434085713669394556458510645792930301585297 : Int) * 230150786626251075585001 * 36707783517184730608805432387909246466902685810693 := rfl
  have hBridge23 : ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH3) = N3.frac (3734301372310035527451748336434085713669394556458510645792930301585297) (1206903607398028452399019623976223008667877925648442450916610835273745099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206903607398028452399019623976223008667877925648442450916610835273745099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6034518036990142261995098119881115043339389628242212254583054176368725495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1206903607398028452399019623976223008667877925648442450916610835273745099 + (3734301372310035527451748336434085713669394556458510645792930301585297 : Int) * 5) * (6034518036990142261995098119881115043339389628242212254583054176368725495 : Int) = (1225575114259578630036278365658393437236224898430735004145575486781671584 : Int) * 5 * 1206903607398028452399019623976223008667877925648442450916610835273745099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH3)) = N3.frac (1225575114259578630036278365658393437236224898430735004145575486781671584) (6034518036990142261995098119881115043339389628242212254583054176368725495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6034518036990142261995098119881115043339389628242212254583054176368725495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6034518036990142261995098119881115043339389628242212254583054176368725495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1225575114259578630036278365658393437236224898430735004145575486781671584 : Int) * 6034518036990142261995098119881115043339389628242212254583054176368725495 = (1225575114259578630036278365658393437236224898430735004145575486781671584 : Int) * 6034518036990142261995098119881115043339389628242212254583054176368725495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH3)) = q11EdgeS000G002082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 2 3 q11EdgeS000G002082F04LogH3 q11EdgeS000G002082F04LogH2 q11EdgeS000G002082F04LogH3_exact hBridge32
theorem q11EdgeS000G002082F04LogH1_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 1 5 = q11EdgeS000G002082F04LogH1 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH1 = N3.frac (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629) (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F04LogH2 = N3.frac (1225575114259578630036278365658393437236224898430735004145575486781671584) (6034518036990142261995098119881115043339389628242212254583054176368725495) := rfl
  have hInt19 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6034518036990142261995098119881115043339389628242212254583054176368725495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902167634133405369321 : Int) * (1225575114259578630036278365658393437236224898430735004145575486781671584 : Int) * (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) = (6007974658322656535390329910546822347456452369250107744248263892170428227364505507357251074464 : Int) * 230150786626251075585001 * 6034518036990142261995098119881115043339389628242212254583054176368725495 := rfl
  have hBridge23 : ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH2) = N3.frac (6007974658322656535390329910546822347456452369250107744248263892170428227364505507357251074464) (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 + (6007974658322656535390329910546822347456452369250107744248263892170428227364505507357251074464 : Int) * 3) * (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) = (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629 : Int) * 3 * 1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH2)) = N3.frac (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629) (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629 : Int) * 1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 = (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629 : Int) * 1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH2)) = q11EdgeS000G002082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 1 4 q11EdgeS000G002082F04LogH2 q11EdgeS000G002082F04LogH1 q11EdgeS000G002082F04LogH2_exact hBridge32
theorem q11EdgeS000G002082F04LogH0_exact : hsum (q11EdgeS000G002082F04LogY ^ 2) 0 6 = q11EdgeS000G002082F04LogH0 := by
  have hBridge1 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt2 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge6 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge8 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F04LogH0 = N3.frac (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404) (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F04LogH1 = N3.frac (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629) (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495) := rfl
  have hInt19 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4902167634133405369321 : Int) * (468957665699516565586108730768011125512925169375493266000996289790163283017359266791869887174629 : Int) * (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) = (2298909090570923547851618521218936456096742494148199749154610781640834500376287932180900235487209162896495982966156909 : Int) * 230150786626251075585001 * 1388849073123581727152155202572392909496406151018729474770244077693978564369984283853537908300495 := rfl
  have hBridge23 : ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH1) = N3.frac (2298909090570923547851618521218936456096742494148199749154610781640834500376287932180900235487209162896495982966156909) (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 + (2298909090570923547851618521218936456096742494148199749154610781640834500376287932180900235487209162896495982966156909 : Int) * 1) * (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) = (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404 : Int) * 1 * 319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH1)) = N3.frac (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404) (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404 : Int) * 319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 = (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404 : Int) * 319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F04LogY ^ 2) * q11EdgeS000G002082F04LogH1)) = q11EdgeS000G002082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 0 5 q11EdgeS000G002082F04LogH1 q11EdgeS000G002082F04LogH0 q11EdgeS000G002082F04LogH1_exact hBridge32
theorem q11EdgeS000G002082F04LogP0_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F04LogP0 := by
  have hBridge1 : q11EdgeS000G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082F04LogP1_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F04LogP1 := by
  have hBridge1 : q11EdgeS000G002082F04LogP1 = N3.frac (4902167634133405369321) (230150786626251075585001) := rfl
  have hBridge2 : q11EdgeS000G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt4 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge8 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge10 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4902167634133405369321 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 1 * 230150786626251075585001 := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogP0 * (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4902167634133405369321 : Int) * 230150786626251075585001 = (4902167634133405369321 : Int) * 230150786626251075585001 := rfl
  have hBridge19 : (q11EdgeS000G002082F04LogP0 * (q11EdgeS000G002082F04LogY ^ 2)) = q11EdgeS000G002082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 0 q11EdgeS000G002082F04LogP0 q11EdgeS000G002082F04LogP1 q11EdgeS000G002082F04LogP0_exact hBridge19
theorem q11EdgeS000G002082F04LogP2_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F04LogP2 := by
  have hBridge1 : q11EdgeS000G002082F04LogP2 = N3.frac (24031247513145108923392242505591672408001041) (52969384584682150950657189592942635594376170001) := rfl
  have hBridge2 : q11EdgeS000G002082F04LogP1 = N3.frac (4902167634133405369321) (230150786626251075585001) := rfl
  have hBridge3 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt4 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge8 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge10 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge9.trans hBridge8
  have hInt11 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52969384584682150950657189592942635594376170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4902167634133405369321 : Int) * (4902167634133405369321 : Int) * (52969384584682150950657189592942635594376170001 : Int) = (24031247513145108923392242505591672408001041 : Int) * 230150786626251075585001 * 230150786626251075585001 := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogP1 * (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (24031247513145108923392242505591672408001041) (52969384584682150950657189592942635594376170001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52969384584682150950657189592942635594376170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52969384584682150950657189592942635594376170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24031247513145108923392242505591672408001041 : Int) * 52969384584682150950657189592942635594376170001 = (24031247513145108923392242505591672408001041 : Int) * 52969384584682150950657189592942635594376170001 := rfl
  have hBridge19 : (q11EdgeS000G002082F04LogP1 * (q11EdgeS000G002082F04LogY ^ 2)) = q11EdgeS000G002082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 1 q11EdgeS000G002082F04LogP1 q11EdgeS000G002082F04LogP2 q11EdgeS000G002082F04LogP1_exact hBridge19
theorem q11EdgeS000G002082F04LogP3_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F04LogP3 := by
  have hBridge1 : q11EdgeS000G002082F04LogP3 = N3.frac (117805203766788839959393522755780475306038397293718418269957463161) (12190945529273014670697167918951747562301797228772145968854654901755001) := rfl
  have hBridge2 : q11EdgeS000G002082F04LogP2 = N3.frac (24031247513145108923392242505591672408001041) (52969384584682150950657189592942635594376170001) := rfl
  have hBridge3 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt4 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge8 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge10 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge9.trans hBridge8
  have hInt11 : (52969384584682150950657189592942635594376170001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12190945529273014670697167918951747562301797228772145968854654901755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24031247513145108923392242505591672408001041 : Int) * (4902167634133405369321 : Int) * (12190945529273014670697167918951747562301797228772145968854654901755001 : Int) = (117805203766788839959393522755780475306038397293718418269957463161 : Int) * 52969384584682150950657189592942635594376170001 * 230150786626251075585001 := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogP2 * (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (117805203766788839959393522755780475306038397293718418269957463161) (12190945529273014670697167918951747562301797228772145968854654901755001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12190945529273014670697167918951747562301797228772145968854654901755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12190945529273014670697167918951747562301797228772145968854654901755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117805203766788839959393522755780475306038397293718418269957463161 : Int) * 12190945529273014670697167918951747562301797228772145968854654901755001 = (117805203766788839959393522755780475306038397293718418269957463161 : Int) * 12190945529273014670697167918951747562301797228772145968854654901755001 := rfl
  have hBridge19 : (q11EdgeS000G002082F04LogP2 * (q11EdgeS000G002082F04LogY ^ 2)) = q11EdgeS000G002082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 2 q11EdgeS000G002082F04LogP2 q11EdgeS000G002082F04LogP3 q11EdgeS000G002082F04LogP2_exact hBridge19
theorem q11EdgeS000G002082F04LogP4_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F04LogP4 := by
  have hBridge1 : q11EdgeS000G002082F04LogP4 = N3.frac (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681) (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001) := rfl
  have hBridge2 : q11EdgeS000G002082F04LogP3 = N3.frac (117805203766788839959393522755780475306038397293718418269957463161) (12190945529273014670697167918951747562301797228772145968854654901755001) := rfl
  have hBridge3 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt4 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge8 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge10 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge9.trans hBridge8
  have hInt11 : (12190945529273014670697167918951747562301797228772145968854654901755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117805203766788839959393522755780475306038397293718418269957463161 : Int) * (4902167634133405369321 : Int) * (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 : Int) = (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681 : Int) * 12190945529273014670697167918951747562301797228772145968854654901755001 * 230150786626251075585001 := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogP3 * (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681) (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681 : Int) * 2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 = (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681 : Int) * 2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 := rfl
  have hBridge19 : (q11EdgeS000G002082F04LogP3 * (q11EdgeS000G002082F04LogY ^ 2)) = q11EdgeS000G002082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 3 q11EdgeS000G002082F04LogP3 q11EdgeS000G002082F04LogP4 q11EdgeS000G002082F04LogP3_exact hBridge19
theorem q11EdgeS000G002082F04LogP5_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F04LogP5 := by
  have hBridge1 : q11EdgeS000G002082F04LogP5 = N3.frac (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601) (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001) := rfl
  have hBridge2 : q11EdgeS000G002082F04LogP4 = N3.frac (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681) (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001) := rfl
  have hBridge3 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt4 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge8 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge10 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge9.trans hBridge8
  have hInt11 : (2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577500857038042982077788927071633588000807787970302594445035182967285160325953457083681 : Int) * (4902167634133405369321 : Int) * (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 : Int) = (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601 : Int) * 2805755703279963085155869096105844261608901315189352474283321369078744574484816735057652340001 * 230150786626251075585001 := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogP4 * (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601) (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601 : Int) * 645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 = (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601 : Int) * 645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 := rfl
  have hBridge19 : (q11EdgeS000G002082F04LogP4 * (q11EdgeS000G002082F04LogY ^ 2)) = q11EdgeS000G002082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 4 q11EdgeS000G002082F04LogP4 q11EdgeS000G002082F04LogP5 q11EdgeS000G002082F04LogP4_exact hBridge19
theorem q11EdgeS000G002082F04LogP6_exact : (q11EdgeS000G002082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F04LogP6 := by
  have hBridge1 : q11EdgeS000G002082F04LogP6 = N3.frac (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921) (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001) := rfl
  have hBridge2 : q11EdgeS000G002082F04LogP5 = N3.frac (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601) (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001) := rfl
  have hBridge3 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hInt4 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge8 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge10 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge9.trans hBridge8
  have hInt11 : (645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2831006010056197128558933094745308190371926317873188048675190944525557795416979412980035545464459187407150601 : Int) * (4902167634133405369321 : Int) * (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 : Int) = (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921 : Int) * 645746882190973809107436005195530844777710121993433887879065893644995408475168950293441147692006630513353427627925001 * 230150786626251075585001 := rfl
  have hBridge15 : (q11EdgeS000G002082F04LogP5 * (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921) (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921 : Int) * 148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 = (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921 : Int) * 148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 := rfl
  have hBridge19 : (q11EdgeS000G002082F04LogP5 * (q11EdgeS000G002082F04LogY ^ 2)) = q11EdgeS000G002082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04LogY ^ 2) 5 q11EdgeS000G002082F04LogP5 q11EdgeS000G002082F04LogP6 q11EdgeS000G002082F04LogP5_exact hBridge19
def q11EdgeS000G002082F04LogPositive : QI := ⟨((4249496682573 : Rat) / 1099511627776), ((4249496682637 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F04LogPositive_exact : logPos q11EdgeS000G002082F04LogArgument q11EdgeS000G002082F04LogK = q11EdgeS000G002082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082F04LogArgument q11EdgeS000G002082F04LogK q11EdgeS000G002082F04LogDown q11EdgeS000G002082F04LogUp q11EdgeS000G002082F04LogY q11EdgeS000G002082F04LogH0 q11EdgeS000G002082F04LogP6 q11EdgeS000G002082F04LogPositive
    q11EdgeS000G002082F04LogDown_exact q11EdgeS000G002082F04LogUp_exact q11EdgeS000G002082F04LogY_exact q11EdgeS000G002082F04LogH0_exact q11EdgeS000G002082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04LogDown = N3.frac (204862425555) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G002082F04LogUp = N3.frac (819449702221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082F04LogY = N3.frac (-70015481389) (479740332499) := rfl
  have hBridge7 : q11EdgeS000G002082F04LogH0 = N3.frac (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404) (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495) := rfl
  have hBridge8 : q11EdgeS000G002082F04LogP6 = N3.frac (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921) (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204862425555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204862425554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479740332499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479740332498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70015481389 : Int) * 1 < (0 : Int) * 479740332499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70015481388 rfl
  have hBridge16 : q11EdgeS000G002082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082F04LogY) = N3.frac (70015481389) (479740332499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70015481389) (479740332499))
  have hInt18 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70015481389 : Int) * (321943615775102959056032441093006704621063252880897974249292228135913561695584918327434268343030491267006442658789032404 : Int) * (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) = (-22541037238609088039346468387527649745448274479474312749659121245472398141409929132623559023292283229164616615719539175559579929156 : Int) * 479740332499 * 319644706684532035508180822571787768164966510386749774500137617354272727195208630395253368107543282104109946675822875495 := rfl
  have hBridge22 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0) = N3.frac (-22541037238609088039346468387527649745448274479474312749659121245472398141409929132623559023292283229164616615719539175559579929156) (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22541037238609088039346468387527649745448274479474312749659121245472398141409929132623559023292283229164616615719539175559579929156 : Int) * (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) = (-45082074477218176078692936775055299490896548958948625499318242490944796282819858265247118046584566458329233231439078351119159858312 : Int) * 1 * 153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) = N3.frac (-45082074477218176078692936775055299490896548958948625499318242490944796282819858265247118046584566458329233231439078351119159858312) (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71298601826863134713570349359865597806984023628642219062654961168107101083482300214030020933649996322962551589429165783227687306081072330094469486822499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70015481389 : Int) * (13878066034534639487066856496532089470214594941279271175397209921900276083214136873176182438928262748963667920761430512322672111921 : Int) * (71298601826863134713570349359865597806984023628642219062654961168107101083482300214030020933649996322962551589429165783227687306081072330094469486822499 : Int) = (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * 479740332499 * 148619152897701703799248630119429965661899927070034535796977202670163401961106665168685035667328807211826160971448011293065786411389828510001 := rfl
  have hBridge32 : ((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) = N3.frac (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269) (71298601826863134713570349359865597806984023628642219062654961168107101083482300214030020933649996322962551589429165783227687306081072330094469486822499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479740332499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70015481389 : Int) * (-70015481389 : Int) * (230150786626251075585001 : Int) = (4902167634133405369321 : Int) * 479740332499 * 479740332499 := rfl
  have hBridge37 : (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) = N3.frac (4902167634133405369321) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082F04LogY ^ 2) = (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogY) := pow_two q11EdgeS000G002082F04LogY
  have hBridge39 : (q11EdgeS000G002082F04LogY ^ 2) = N3.frac (4902167634133405369321) (230150786626251075585001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 230150786626251075585001 - (4902167634133405369321 : Int) * 1) * (230150786626251075585001 : Int) = (225248618992117670215680 : Int) * 1 * 230150786626251075585001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2)) = N3.frac (225248618992117670215680) (230150786626251075585001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (71298601826863134713570349359865597806984023628642219062654961168107101083482300214030020933649996322962551589429165783227687306081072330094469486822499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230150786626251075585001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69779955276233673420814746009566730767508700891677469109361339121853469557871612752551570338723841277427179179159954389024035654058301661895291379384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225248618992117670215680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * 230150786626251075585001 * (69779955276233673420814746009566730767508700891677469109361339121853469557871612752551570338723841277427179179159954389024035654058301661895291379384320 : Int) = (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * 71298601826863134713570349359865597806984023628642219062654961168107101083482300214030020933649996322962551589429165783227687306081072330094469486822499 * (225248618992117670215680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))) = N3.frac (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269) (69779955276233673420814746009566730767508700891677469109361339121853469557871612752551570338723841277427179179159954389024035654058301661895291379384320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69779955276233673420814746009566730767508700891677469109361339121853469557871612752551570338723841277427179179159954389024035654058301661895291379384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * (34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 : Int) = (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * 1 * 69779955276233673420814746009566730767508700891677469109361339121853469557871612752551570338723841277427179179159954389024035654058301661895291379384320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2)))) = N3.frac (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269) (34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G002082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G002082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819449702221 : Int) * 274877906944 - (204862425555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G002082F04LogUp - q11EdgeS000G002082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819449702220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204862425555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (819449702220 : Int) = (1 : Int) * 1099511627776 * (204862425555 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082F04LogUp - q11EdgeS000G002082F04LogDown) / q11EdgeS000G002082F04LogDown) = N3.frac (1) (819449702220) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-45082074477218176078692936775055299490896548958948625499318242490944796282819858265247118046584566458329233231439078351119159858312 : Int) * 34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 - (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * 153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005) * (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 : Int) = (-338489167275171734148280678749710027884586039349552529954614565269020539473681923958924068199731432481029541092551426787249449250650544638073884360453949 : Int) * 153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 * 34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) = N3.frac (-338489167275171734148280678749710027884586039349552529954614565269020539473681923958924068199731432481029541092551426787249449250650544638073884360453949) (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-338489167275171734148280678749710027884586039349552529954614565269020539473681923958924068199731432481029541092551426787249449250650544638073884360453949 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280) * (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 : Int) = (424377534808879170946518286483510715813411048405203591616035582739978273543648351549294689195571799183598425068128102432250508992937625477390995248930320228188538926931 : Int) * 1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogK : Rat) * L2.lo)) = N3.frac (424377534808879170946518286483510715813411048405203591616035582739978273543648351549294689195571799183598425068128102432250508992937625477390995248930320228188538926931) (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (230273852411571122288688661831570211532778712942535648060892419102116449540976322083420182117788676215509691291227849483779317658392395484254461551968256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-45082074477218176078692936775055299490896548958948625499318242490944796282819858265247118046584566458329233231439078351119159858312 : Int) * 34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 + (971679474156273082282553997231676253343092841947312358832507505969334923618241215545565654870850409606167670343248264744544784414954100538269 : Int) * 153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005) * (230273852411571122288688661831570211532778712942535648060892419102116449540976322083420182117788676215509691291227849483779317658392395484254461551968256 : Int) = (-67697833442208177770793331063812292813459081325781680477218389917215008815941163800024029594744819851910682811708872108919012755502117773337382744985639 : Int) * 153346457866382726614911942255204788196322160776139073902609292070796430822956908025493248607262456546659462152712426054401579212005 * 34889977638116836710407373004783365383754350445838734554680669560926734778935806376275785169361920638713589589579977194512017827029150830947645689692160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) = N3.frac (-67697833442208177770793331063812292813459081325781680477218389917215008815941163800024029594744819851910682811708872108919012755502117773337382744985639) (230273852411571122288688661831570211532778712942535648060892419102116449540976322083420182117788676215509691291227849483779317658392395484254461551968256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (230273852411571122288688661831570211532778712942535648060892419102116449540976322083420182117788676215509691291227849483779317658392395484254461551968256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819449702220 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67697833442208177770793331063812292813459081325781680477218389917215008815941163800024029594744819851910682811708872108919012755502117773337382744985639 : Int) * 819449702220 + (1 : Int) * 230273852411571122288688661831570211532778712942535648060892419102116449540976322083420182117788676215509691291227849483779317658392395484254461551968256) * (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 : Int) = (-338489167209635837074780403055316705501096057186592006635662997480348251549551615721062811896952315927207835820770443770206051238638112920945441883672771 : Int) * 230273852411571122288688661831570211532778712942535648060892419102116449540976322083420182117788676215509691291227849483779317658392395484254461551968256 * 819449702220 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogUp - q11EdgeS000G002082F04LogDown) / q11EdgeS000G002082F04LogDown)) = N3.frac (-338489167209635837074780403055316705501096057186592006635662997480348251549551615721062811896952315927207835820770443770206051238638112920945441883672771) (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-338489167209635837074780403055316705501096057186592006635662997480348251549551615721062811896952315927207835820770443770206051238638112920945441883672771 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280) * (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 : Int) = (424377534815129161131341178793342378568628661817861103295201892971849721809292146640058234211765990755437215078133542505598429291585436146492884096904425096555508402349 : Int) * 1151369262057855611443443309157851057663893564712678240304462095510582247704881610417100910588943381077548456456139247418896588291961977421272307759841280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogUp - q11EdgeS000G002082F04LogDown) / q11EdgeS000G002082F04LogDown)) + ((q11EdgeS000G002082F04LogK : Rat) * L2.hi)) = N3.frac (424377534815129161131341178793342378568628661817861103295201892971849721809292146640058234211765990755437215078133542505598429291585436146492884096904425096555508402349) (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249496682573 : Int) * 109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 ≤ (424377534808879170946518286483510715813411048405203591616035582739978273543648351549294689195571799183598425068128102432250508992937625477390995248930320228188538926931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56743622514291216378779948138330463027051384993991060712837917007505474547345651680323955246025572606544278352601425789468058674209123036518640352520195377044134035456 rfl
  have hInt115 : (424377534808879170946518286483510715813411048405203591616035582739978273543648351549294689195571799183598425068128102432250508992937625477390995248930320228188538926931 : Int) * 1099511627776 < ((4249496682573 : Int)+1) * 109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53059506878128180159329193131148435752235339546021131088658788573261417666941306100237578738057925497317383220440418332359695183590595574366246175479804622955865964543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogK : Rat) * L2.lo))) = N3.frac (4249496682573) 1099511627776 := root129_rdn_cert (4249496682573 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249496682637 : Int)-1) * 109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 < (424377534815129161131341178793342378568628661817861103295201892971849721809292146640058234211765990755437215078133542505598429291585436146492884096904425096555508402349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11083352490510648329268092695151000388938807327103806883325542755772461886890354980875169917613237422588340912957927664885926155704365783000232803213014205994132045823 rfl
  have hInt119 : (424377534815129161131341178793342378568628661817861103295201892971849721809292146640058234211765990755437215078133542505598429291585436146492884096904425096555508402349 : Int) * 1099511627776 ≤ (4249496682637 : Int) * 109803129392419396538109141269478898779286724540012191801496705580766892214286957780561533984083498103861661573041844121827753857799718610884886528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98719776901908748208841048574327898390347917212908384918171162824994430327396602799686364066470260681273320660083916456941827702095352827884653724786985794005867954176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogUp - q11EdgeS000G002082F04LogDown) / q11EdgeS000G002082F04LogDown)) + ((q11EdgeS000G002082F04LogK : Rat) * L2.hi))) = N3.frac (4249496682637) 1099511627776 := root129_rup_cert (4249496682637 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082F04LogPositive.lo = N3.frac (4249496682573) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G002082F04LogPositive.hi = N3.frac (4249496682637) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249496682573 : Int) * 1099511627776 = (4249496682573 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogK : Rat) * L2.lo))) = q11EdgeS000G002082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249496682637 : Int) * 1099511627776 = (4249496682637 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082F04LogY * q11EdgeS000G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F04LogY) * q11EdgeS000G002082F04LogP6) / ((1 : Rat) - (q11EdgeS000G002082F04LogY ^ 2))))) + ((q11EdgeS000G002082F04LogUp - q11EdgeS000G002082F04LogDown) / q11EdgeS000G002082F04LogDown)) + ((q11EdgeS000G002082F04LogK : Rat) * L2.hi))) = q11EdgeS000G002082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082F04LogValue : QI := ⟨((4249496682573 : Rat) / 1099511627776), ((4249496682637 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082F04LogValue_exact : logI q11EdgeS000G002082F04LogArgument = q11EdgeS000G002082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082F04LogArgument q11EdgeS000G002082F04LogK q11EdgeS000G002082F04LogPositive q11EdgeS000G002082F04LogValue q11EdgeS000G002082F04LogK_exact q11EdgeS000G002082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04LogArgument = N3.frac (74529064296140913455530159119426709104933641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (74529064296140913455530159119426709104933641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74529064296140913455530159119426709104933640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F04LogPositive.lo = N3.frac (4249496682573) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082F04LogPositive.hi = N3.frac (4249496682637) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082F04LogValue.lo = N3.frac (4249496682573) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082F04LogValue.hi = N3.frac (4249496682637) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249496682573 : Int) * 1099511627776 = (4249496682573 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082F04LogPositive.lo = q11EdgeS000G002082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249496682637 : Int) * 1099511627776 = (4249496682637 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082F04LogPositive.hi = q11EdgeS000G002082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082F04AtanMagnitude : Rat := ((8633019991256044661629 : Rat) / 5488780775000000000)
def q11EdgeS000G002082F04AtanReduced : Rat := ((5488780775000000000 : Rat) / 8633019991256044661629)
def q11EdgeS000G002082F04AtanRatio : Rat := ((5488780775000000000 : Rat) / 8633019991256044661629)
def q11EdgeS000G002082F04AtanDown : Rat := ((699057605 : Rat) / 1099511627776)
def q11EdgeS000G002082F04AtanUp : Rat := ((349528803 : Rat) / 549755813888)
def q11EdgeS000G002082F04AtanIndex : Nat := 0
theorem q11EdgeS000G002082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082F04AtanArgument = q11EdgeS000G002082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082F04AtanArgument = N3.frac (8633019991256044661629) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (8633019991256044661629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633019991256044661629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082F04AtanMagnitude = N3.frac (8633019991256044661629) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633019991256044661629 : Int) * 5488780775000000000 = (8633019991256044661629 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082F04AtanArgument = q11EdgeS000G002082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082F04AtanMagnitude = q11EdgeS000G002082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G002082F04AtanMagnitude = N3.frac (8633019991256044661629) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (8633019991256044661629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8627531210481044661628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (8633019991256044661629 : Int) = (5488780775000000000 : Int) * 1 * (8633019991256044661629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082F04AtanMagnitude) = N3.frac (5488780775000000000) (8633019991256044661629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082F04AtanReduced = N3.frac (5488780775000000000) (8633019991256044661629) := rfl
  have hInt14 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 8633019991256044661629 = (5488780775000000000 : Int) * 8633019991256044661629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082F04AtanMagnitude) = q11EdgeS000G002082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082F04AtanIndex_exact : atIdx q11EdgeS000G002082F04AtanReduced = q11EdgeS000G002082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G002082F04AtanReduced = N3.frac (5488780775000000000) (8633019991256044661629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8633019991256044661629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633019991256044661628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 8633019991256044661629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589109745056044661628 rfl
  have hBridge13 : q11EdgeS000G002082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082F04AtanIndex]
theorem q11EdgeS000G002082F04AtanRatio_exact : (q11EdgeS000G002082F04AtanReduced - (q11EdgeS000G002082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082F04AtanReduced * ((q11EdgeS000G002082F04AtanIndex : Rat) / 4)) = q11EdgeS000G002082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G002082F04AtanReduced = N3.frac (5488780775000000000) (8633019991256044661629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 8633019991256044661629) * (8633019991256044661629 : Int) = (5488780775000000000 : Int) * 8633019991256044661629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082F04AtanReduced - ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (8633019991256044661629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8633019991256044661629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082F04AtanReduced * ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082F04AtanReduced * ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (8633019991256044661629 : Int) = (5488780775000000000 : Int) * 8633019991256044661629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F04AtanReduced - ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F04AtanReduced * ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (8633019991256044661629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082F04AtanRatio = N3.frac (5488780775000000000) (8633019991256044661629) := rfl
  have hInt35 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8633019991256044661629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 8633019991256044661629 = (5488780775000000000 : Int) * 8633019991256044661629 := rfl
  have hBridge38 : ((q11EdgeS000G002082F04AtanReduced - ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F04AtanReduced * ((q11EdgeS000G002082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082F04AtanDown_exact : rdn q11EdgeS000G002082F04AtanRatio = q11EdgeS000G002082F04AtanDown := by
  have hBridge1 : q11EdgeS000G002082F04AtanRatio = N3.frac (5488780775000000000) (8633019991256044661629) := rfl
  have hInt2 : 0 < (8633019991256044661629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (699057605 : Int) * 8633019991256044661629 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5421293283468595861455 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((699057605 : Int)+1) * 8633019991256044661629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3211726707787448800173 rfl
  have hBridge5 : (rdn q11EdgeS000G002082F04AtanRatio) = N3.frac (699057605) 1099511627776 := root129_rdn_cert (699057605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699057605 : Int) * 1099511627776 = (699057605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082F04AtanRatio) = q11EdgeS000G002082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082F04AtanUp_exact : rup q11EdgeS000G002082F04AtanRatio = q11EdgeS000G002082F04AtanUp := by
  have hBridge1 : q11EdgeS000G002082F04AtanRatio = N3.frac (5488780775000000000) (8633019991256044661629) := rfl
  have hInt2 : 0 < (8633019991256044661629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((699057606 : Int)-1) * 8633019991256044661629 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5421293283468595861454 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (699057606 : Int) * 8633019991256044661629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3211726707787448800174 rfl
  have hBridge5 : (rup q11EdgeS000G002082F04AtanRatio) = N3.frac (699057606) 1099511627776 := root129_rup_cert (699057606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F04AtanUp = N3.frac (349528803) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699057606 : Int) * 549755813888 = (349528803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082F04AtanRatio) = q11EdgeS000G002082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082F04AtanH0 : Rat := ((1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G002082F04AtanH1 : Rat := ((493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G002082F04AtanH2 : Rat := ((1224424662358143962439509399240993202682566432307194091584071912883884534893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G002082F04AtanH3 : Rat := ((144688616605735581083374441005059042094889917333199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G002082F04AtanH4 : Rat := ((13298179617627104946743711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G002082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F04AtanP1 : Rat := ((488681535108336025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G002082F04AtanP2 : Rat := ((238809642755839854997333444312800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G002082F04AtanP3 : Rat := ((116701862820597137982112063900603920530367051330015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G002082F04AtanP4 : Rat := ((57030045473171854933784107984323753419335208607051685331049231000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G002082F04AtanP5 : Rat := ((27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G002082F04AtanP6 : Rat := ((13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G002082F04AtanH6_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 6 0 = q11EdgeS000G002082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082F04AtanH5_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 5 1 = q11EdgeS000G002082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-488681535108336025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH6)) = q11EdgeS000G002082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F04AtanDown ^ 2) 5 0 q11EdgeS000G002082F04AtanH6 q11EdgeS000G002082F04AtanH5 q11EdgeS000G002082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e4e0e0d298d1e364 : q11EdgeS000G002082F04AtanH4 = N3.frac (13298179617627104946743711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanH4_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 4 2 = q11EdgeS000G002082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH4 = N3.frac (13298179617627104946743711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4e0e0d298d1e364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-488681535108336025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-488681535108336025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH5) = N3.frac (-488681535108336025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-488681535108336025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298179617627104946743711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH5)) = N3.frac (13298179617627104946743711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298179617627104946743711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298179617627104946743711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH5)) = q11EdgeS000G002082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F04AtanDown ^ 2) 4 1 q11EdgeS000G002082F04AtanH5 q11EdgeS000G002082F04AtanH4 q11EdgeS000G002082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_360677e5fd516264 : q11EdgeS000G002082F04AtanH3 = N3.frac (144688616605735581083374441005059042094889917333199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanH3_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 3 3 = q11EdgeS000G002082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH3 = N3.frac (144688616605735581083374441005059042094889917333199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_360677e5fd516264
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F04AtanH4 = N3.frac (13298179617627104946743711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4e0e0d298d1e364
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-488681535108336025 : Int) * (13298179617627104946743711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6498574829688398622490550425264435343488775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH4) = N3.frac (-6498574829688398622490550425264435343488775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6498574829688398622490550425264435343488775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688616605735581083374441005059042094889917333199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH4)) = N3.frac (144688616605735581083374441005059042094889917333199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688616605735581083374441005059042094889917333199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688616605735581083374441005059042094889917333199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH4)) = q11EdgeS000G002082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F04AtanDown ^ 2) 3 2 q11EdgeS000G002082F04AtanH4 q11EdgeS000G002082F04AtanH3 q11EdgeS000G002082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eddef6424c38514e : q11EdgeS000G002082F04AtanH2 = N3.frac (1224424662358143962439509399240993202682566432307194091584071912883884534893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanH2_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 2 4 = q11EdgeS000G002082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH2 = N3.frac (1224424662358143962439509399240993202682566432307194091584071912883884534893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eddef6424c38514e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F04AtanH3 = N3.frac (144688616605735581083374441005059042094889917333199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_360677e5fd516264
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-488681535108336025 : Int) * (144688616605735581083374441005059042094889917333199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-70706655275592343153754769865757175981645521969278840236922380193975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH3) = N3.frac (-70706655275592343153754769865757175981645521969278840236922380193975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-70706655275592343153754769865757175981645521969278840236922380193975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224424662358143962439509399240993202682566432307194091584071912883884534893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH3)) = N3.frac (1224424662358143962439509399240993202682566432307194091584071912883884534893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224424662358143962439509399240993202682566432307194091584071912883884534893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224424662358143962439509399240993202682566432307194091584071912883884534893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH3)) = q11EdgeS000G002082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F04AtanDown ^ 2) 2 3 q11EdgeS000G002082F04AtanH3 q11EdgeS000G002082F04AtanH2 q11EdgeS000G002082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6acb5eb1eaf64b66 : q11EdgeS000G002082F04AtanH1 = N3.frac (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanH1_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 1 5 = q11EdgeS000G002082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH1 = N3.frac (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6acb5eb1eaf64b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F04AtanH2 = N3.frac (1224424662358143962439509399240993202682566432307194091584071912883884534893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eddef6424c38514e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-488681535108336025 : Int) * (1224424662358143962439509399240993202682566432307194091584071912883884534893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-119670744725136762429554048227292428895077980502000356858565566144837455126051727564856284065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH2) = N3.frac (-119670744725136762429554048227292428895077980502000356858565566144837455126051727564856284065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-119670744725136762429554048227292428895077980502000356858565566144837455126051727564856284065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH2)) = N3.frac (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH2)) = q11EdgeS000G002082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F04AtanDown ^ 2) 1 4 q11EdgeS000G002082F04AtanH2 q11EdgeS000G002082F04AtanH1 q11EdgeS000G002082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d7089466218fb44f : q11EdgeS000G002082F04AtanH0 = N3.frac (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanH0_exact : hsum (-q11EdgeS000G002082F04AtanDown ^ 2) 0 6 = q11EdgeS000G002082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge8 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (-488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F04AtanH0 = N3.frac (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7089466218fb44f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F04AtanH1 = N3.frac (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6acb5eb1eaf64b66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-488681535108336025 : Int) * (493412885626985503896487584571118311180795849586406287857409752841366611817872841003576677226064991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-241121766390429104179491276161423889348725265935554618564500010403967186779973354668505158666817489805021092516600775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH1) = N3.frac (-241121766390429104179491276161423889348725265935554618564500010403967186779973354668505158666817489805021092516600775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-241121766390429104179491276161423889348725265935554618564500010403967186779973354668505158666817489805021092516600775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH1)) = N3.frac (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F04AtanDown ^ 2)) * q11EdgeS000G002082F04AtanH1)) = q11EdgeS000G002082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F04AtanDown ^ 2) 0 5 q11EdgeS000G002082F04AtanH1 q11EdgeS000G002082F04AtanH0 q11EdgeS000G002082F04AtanH1_exact hBridge33
theorem q11EdgeS000G002082F04AtanP0_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf4a6071cd9b373b : q11EdgeS000G002082F04AtanP1 = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanP1_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP1 = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf4a6071cd9b373b
  have hBridge2 : q11EdgeS000G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge10 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (488681535108336025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04AtanP0 * (q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488681535108336025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (488681535108336025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F04AtanP0 * (q11EdgeS000G002082F04AtanDown ^ 2)) = q11EdgeS000G002082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04AtanDown ^ 2) 0 q11EdgeS000G002082F04AtanP0 q11EdgeS000G002082F04AtanP1 q11EdgeS000G002082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e40b134cb6c2c4cd : q11EdgeS000G002082F04AtanP2 = N3.frac (238809642755839854997333444312800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanP2_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP2 = N3.frac (238809642755839854997333444312800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e40b134cb6c2c4cd
  have hBridge2 : q11EdgeS000G002082F04AtanP1 = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf4a6071cd9b373b
  have hBridge3 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge10 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488681535108336025 : Int) * (488681535108336025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238809642755839854997333444312800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04AtanP1 * (q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (238809642755839854997333444312800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238809642755839854997333444312800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238809642755839854997333444312800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F04AtanP1 * (q11EdgeS000G002082F04AtanDown ^ 2)) = q11EdgeS000G002082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04AtanDown ^ 2) 1 q11EdgeS000G002082F04AtanP1 q11EdgeS000G002082F04AtanP2 q11EdgeS000G002082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fd464592b3443f39 : q11EdgeS000G002082F04AtanP3 = N3.frac (116701862820597137982112063900603920530367051330015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanP3_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP3 = N3.frac (116701862820597137982112063900603920530367051330015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd464592b3443f39
  have hBridge2 : q11EdgeS000G002082F04AtanP2 = N3.frac (238809642755839854997333444312800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e40b134cb6c2c4cd
  have hBridge3 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge10 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238809642755839854997333444312800625 : Int) * (488681535108336025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (116701862820597137982112063900603920530367051330015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04AtanP2 * (q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (116701862820597137982112063900603920530367051330015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116701862820597137982112063900603920530367051330015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (116701862820597137982112063900603920530367051330015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F04AtanP2 * (q11EdgeS000G002082F04AtanDown ^ 2)) = q11EdgeS000G002082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04AtanDown ^ 2) 2 q11EdgeS000G002082F04AtanP2 q11EdgeS000G002082F04AtanP3 q11EdgeS000G002082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a2e6ef527d2d263 : q11EdgeS000G002082F04AtanP4 = N3.frac (57030045473171854933784107984323753419335208607051685331049231000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanP4_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP4 = N3.frac (57030045473171854933784107984323753419335208607051685331049231000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a2e6ef527d2d263
  have hBridge2 : q11EdgeS000G002082F04AtanP3 = N3.frac (116701862820597137982112063900603920530367051330015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd464592b3443f39
  have hBridge3 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge10 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116701862820597137982112063900603920530367051330015625 : Int) * (488681535108336025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57030045473171854933784107984323753419335208607051685331049231000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04AtanP3 * (q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (57030045473171854933784107984323753419335208607051685331049231000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57030045473171854933784107984323753419335208607051685331049231000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57030045473171854933784107984323753419335208607051685331049231000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F04AtanP3 * (q11EdgeS000G002082F04AtanDown ^ 2)) = q11EdgeS000G002082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04AtanDown ^ 2) 3 q11EdgeS000G002082F04AtanP3 q11EdgeS000G002082F04AtanP4 q11EdgeS000G002082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72898820ea26f790 : q11EdgeS000G002082F04AtanP5 = N3.frac (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanP5_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP5 = N3.frac (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72898820ea26f790
  have hBridge2 : q11EdgeS000G002082F04AtanP4 = N3.frac (57030045473171854933784107984323753419335208607051685331049231000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a2e6ef527d2d263
  have hBridge3 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge10 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57030045473171854933784107984323753419335208607051685331049231000390625 : Int) * (488681535108336025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04AtanP4 * (q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F04AtanP4 * (q11EdgeS000G002082F04AtanDown ^ 2)) = q11EdgeS000G002082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04AtanDown ^ 2) 4 q11EdgeS000G002082F04AtanP4 q11EdgeS000G002082F04AtanP5 q11EdgeS000G002082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88113c1b0c28d105 : q11EdgeS000G002082F04AtanP6 = N3.frac (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanP6_exact : (q11EdgeS000G002082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G002082F04AtanP6 = N3.frac (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88113c1b0c28d105
  have hBridge2 : q11EdgeS000G002082F04AtanP5 = N3.frac (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72898820ea26f790
  have hBridge3 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (699057605 : Int) * (699057605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (488681535108336025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F04AtanDown ^ 2) = (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanDown) := pow_two q11EdgeS000G002082F04AtanDown
  have hBridge10 : (q11EdgeS000G002082F04AtanDown ^ 2) = N3.frac (488681535108336025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27869530169127831819971624153787896225114626180170164054947887924157158990498468759765625 : Int) * (488681535108336025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F04AtanP5 * (q11EdgeS000G002082F04AtanDown ^ 2)) = N3.frac (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F04AtanP5 * (q11EdgeS000G002082F04AtanDown ^ 2)) = q11EdgeS000G002082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F04AtanDown ^ 2) 5 q11EdgeS000G002082F04AtanP5 q11EdgeS000G002082F04AtanP6 q11EdgeS000G002082F04AtanP5_exact hBridge19
def q11EdgeS000G002082F04AtanSeries : QI := ⟨((19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Rat) / (9009 * 2 ^ 520)), ((19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G002082F04AtanShifted : QI := ⟨((19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Rat) / (9009 * 2 ^ 520)), ((19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G002082F04AtanPositive : QI := ⟨((4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G002082F04AtanValue : QI := ⟨((1726409768667 : Rat) / 1099511627776), ((1726409768669 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fc769a2c0291f52 : q11EdgeS000G002082F04AtanSeries.lo = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b4faa74d2171317 : q11EdgeS000G002082F04AtanSeries.hi = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanSeries_exact : atser q11EdgeS000G002082F04AtanRatio = q11EdgeS000G002082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082F04AtanRatio q11EdgeS000G002082F04AtanDown q11EdgeS000G002082F04AtanUp q11EdgeS000G002082F04AtanH0 q11EdgeS000G002082F04AtanP6 q11EdgeS000G002082F04AtanSeries
    q11EdgeS000G002082F04AtanDown_exact q11EdgeS000G002082F04AtanUp_exact q11EdgeS000G002082F04AtanH0_exact q11EdgeS000G002082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04AtanDown = N3.frac (699057605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082F04AtanUp = N3.frac (349528803) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082F04AtanH0 = N3.frac (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7089466218fb44f
  have hBridge7 : q11EdgeS000G002082F04AtanP6 = N3.frac (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88113c1b0c28d105
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (699057605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 699057605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (699057605 : Int) * (1789498924392461262202447806706811067486596765705385958837028369582658398090484167904989561317976850367591093156021496308793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (1250962832235870050010520188893966282024673704634753243985241637357508029302270435706079870284945540463411599200980278538141175020765 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanH0) = N3.frac (1250962832235870050010520188893966282024673704634753243985241637357508029302270435706079870284945540463411599200980278538141175020765) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (699057605 : Int) * (13619324785797472582146463964160386565325090442818166101294327613096019796564530208995428739254062744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) = N3.frac (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) / (13 : Rat)) = N3.frac (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((1250962832235870050010520188893966282024673704634753243985241637357508029302270435706079870284945540463411599200980278538141175020765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanH0) - ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) / (13 : Rat))) = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((1250962832235870050010520188893966282024673704634753243985241637357508029302270435706079870284945540463411599200980278538141175020765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9520692566476719198328472858004765668230333771364856645263000061296270234018987715850493870411114588438673095703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (19660176474486431709173041057012679876326295582953702602290433915461913927802957443157500937884212780952854355976633288812200482849011739599326894179780945945 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanH0) + ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) / (13 : Rat))) = N3.frac (19660176474486431709173041057012679876326295582953702602290433915461913927802957443157500937884212780952854355976633288812200482849011739599326894179780945945) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((349528803 : Int) * 1099511627776 - (699057605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G002082F04AtanUp - q11EdgeS000G002082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((19660176474486431709173041057012679876326295582953702602290433915461913927802957443157500937884212780952854355976633288812200482849011739599326894179780945945 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanH0) + ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F04AtanUp - q11EdgeS000G002082F04AtanDown)) = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082F04AtanSeries.lo = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fc769a2c0291f52
  have hBridge52 : q11EdgeS000G002082F04AtanSeries.hi = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b4faa74d2171317
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanH0) - ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) / (13 : Rat))) = q11EdgeS000G002082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanH0) + ((q11EdgeS000G002082F04AtanDown * q11EdgeS000G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F04AtanUp - q11EdgeS000G002082F04AtanDown)) = q11EdgeS000G002082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_17946aa61f20032f : q11EdgeS000G002082F04AtanShifted.lo = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97e7b17a6d7c589e : q11EdgeS000G002082F04AtanShifted.hi = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanShifted_exact : atanS q11EdgeS000G002082F04AtanReduced = q11EdgeS000G002082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082F04AtanReduced q11EdgeS000G002082F04AtanRatio q11EdgeS000G002082F04AtanIndex q11EdgeS000G002082F04AtanSeries q11EdgeS000G002082F04AtanShifted
    q11EdgeS000G002082F04AtanIndex_exact q11EdgeS000G002082F04AtanRatio_exact q11EdgeS000G002082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04AtanSeries.lo = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fc769a2c0291f52
  have hBridge5 : q11EdgeS000G002082F04AtanSeries.hi = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b4faa74d2171317
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082F04AtanSeries.lo) = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082F04AtanSeries.hi) = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082F04AtanShifted.lo = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17946aa61f20032f
  have hBridge17 : q11EdgeS000G002082F04AtanShifted.hi = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97e7b17a6d7c589e
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082F04AtanSeries.lo) = q11EdgeS000G002082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082F04AtanSeries.hi) = q11EdgeS000G002082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ccb41eb0440e3b6b : q11EdgeS000G002082F04AtanPositive.lo = N3.frac (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_174b014a87f75565 : q11EdgeS000G002082F04AtanPositive.hi = N3.frac (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F04AtanPositive_exact : atanP q11EdgeS000G002082F04AtanMagnitude = q11EdgeS000G002082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082F04AtanMagnitude q11EdgeS000G002082F04AtanReduced q11EdgeS000G002082F04AtanShifted q11EdgeS000G002082F04AtanPositive
    q11EdgeS000G002082F04AtanReduced_exact q11EdgeS000G002082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04AtanMagnitude = N3.frac (8633019991256044661629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (8633019991256044661629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8627531210481044661628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082F04AtanShifted.lo = N3.frac (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17946aa61f20032f
  have hBridge24 : q11EdgeS000G002082F04AtanShifted.hi = N3.frac (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97e7b17a6d7c589e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (19660176502610264398969815069529489319532930831442823269559159013552058977067931438184769409548050463451853524155514111284952748514102552494035056504149141529 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F04AtanShifted.hi) = N3.frac (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (19660176474486431709173041057012679876313099903056565869481550652080719322586790200550389246573878262867897725432282971838031698344621934779750893269136414695 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F04AtanShifted.lo) = N3.frac (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082F04AtanPositive.lo = N3.frac (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccb41eb0440e3b6b
  have hBridge46 : q11EdgeS000G002082F04AtanPositive.hi = N3.frac (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_174b014a87f75565
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F04AtanShifted.hi) = q11EdgeS000G002082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F04AtanShifted.lo) = q11EdgeS000G002082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082F04AtanValue_exact : atanI q11EdgeS000G002082F04AtanArgument = q11EdgeS000G002082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082F04AtanArgument q11EdgeS000G002082F04AtanMagnitude q11EdgeS000G002082F04AtanPositive q11EdgeS000G002082F04AtanValue
    q11EdgeS000G002082F04AtanMagnitude_exact q11EdgeS000G002082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04AtanArgument = N3.frac (8633019991256044661629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (8633019991256044661629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633019991256044661629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F04AtanPositive.lo = N3.frac (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccb41eb0440e3b6b
  have hBridge10 : q11EdgeS000G002082F04AtanPositive.hi = N3.frac (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_174b014a87f75565
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726409768667 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33218792855063547122379013844115791636222038779638570660531065574144156493650642980732674958515982381577893015349858055632364273954770217754923613886756800112748749737951232 rfl
  have hInt13 : (4630399655153444079712648514632763539831823439957764131685058529179819140544480086205793229200474367950585882708634767392856222811822317199202008681868757076155537260638186807 : Int) * 1099511627776 < ((1726409768667 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2915778805798570663572503584027868284595750780500558498184966127943662780687320663513605351217891072795655920715169009916571462148233380383988746891382081599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G002082F04AtanPositive.lo) = N3.frac (1726409768667) 1099511627776 := root129_rdn_cert (1726409768667 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726409768669 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33218809067349297138241498941556025257808270076659863851637796051941716216068023571248897203756147208526253637955452352635766337797250248422181973197842105878453218101428223 rfl
  have hInt17 : (4630399655156126177418910071192594059197982849640581298598665980133202484788251443217315596345158957397084210469857686986087717450597580817943555707354618934247148984746562249 : Int) * 1099511627776 ≤ (1726409768669 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2915778789586284913556641098930428050974164549203537204993859397465865220964903282923089128972650907968707560092563415619568060084390900353321488532070996294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G002082F04AtanPositive.hi) = N3.frac (1726409768669) 1099511627776 := root129_rup_cert (1726409768669 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082F04AtanValue.lo = N3.frac (1726409768667) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082F04AtanValue.hi = N3.frac (1726409768669) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726409768667 : Int) * 1099511627776 = (1726409768667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082F04AtanPositive.lo) = q11EdgeS000G002082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726409768669 : Int) * 1099511627776 = (1726409768669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082F04AtanPositive.hi) = q11EdgeS000G002082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082F04 : EV := ⟨⟨((1772066470255 : Rat) / 274877906944), ((3544132940621 : Rat) / 549755813888)⟩, ⟨((4249496682573 : Rat) / 2199023255552), ((4249496682637 : Rat) / 2199023255552)⟩, ⟨((1726409768667 : Rat) / 1099511627776), ((1726409768669 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082F04AtU_exact : edge q11EdgeS000G002082F04U q11EdgeS000G002082Y = q11EdgeS000G002082F04 := by
  refine q11Edge082_exact q11EdgeS000G002082F04U q11EdgeS000G002082Y q11EdgeS000G002082F04LogArgument q11EdgeS000G002082F04AtanArgument q11EdgeS000G002082F04LogValue q11EdgeS000G002082F04AtanValue q11EdgeS000G002082F04
    q11EdgeS000G002082F04LogArgument_exact q11EdgeS000G002082F04AtanArgument_exact q11EdgeS000G002082F04LogValue_exact q11EdgeS000G002082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F04U = N3.frac (8633019991256044661629) (1250004595902350605000) := rfl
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
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (8633019991256044661629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633019991256044661629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082F04LogValue.lo = N3.frac (4249496682573) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082F04LogValue.hi = N3.frac (4249496682637) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249496682573 : Int) * (2199023255552 : Int) = (4249496682573 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) = N3.frac (4249496682573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249496682637 : Int) * (2199023255552 : Int) = (4249496682637 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) = N3.frac (4249496682637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082F04AtanValue.lo = N3.frac (1726409768667) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082F04AtanValue.hi = N3.frac (1726409768669) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249496682573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050473427021 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050473427021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8633019991256044661629 : Int) * (2050473427021 : Int) * (2748789175936149226496416808960000 : Int) = (17701778087011585351611847970477209 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) - (1 : Rat))) = N3.frac (17701778087011585351611847970477209) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1726409768667 : Int) * (4294983087400233166400651264 : Int) = (29612139837598834302890625 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.lo) = N3.frac (29612139837598834302890625) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17701778087011585351611847970477209 : Int) * 4294983087400233166400651264 + (29612139837598834302890625 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (17720729856507648605565697970477209 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.lo)) = N3.frac (17720729856507648605565697970477209) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249496682637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050473427085 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050473427085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8633019991256044661629 : Int) * (2050473427085 : Int) * (549757835187229845299283361792000 : Int) = (3540355617512819726210446965764293 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) - (1 : Rat))) = N3.frac (3540355617512819726210446965764293) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1726409768669 : Int) * (4294983087400233166400651264 : Int) = (29612139837633139182734375 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.hi) = N3.frac (29612139837633139182734375) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549757835187229845299283361792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3540355617512819726210446965764293 : Int) * 4294983087400233166400651264 + (29612139837633139182734375 : Int) * 549757835187229845299283361792000) * (549757835187229845299283361792000 : Int) = (3544145971412036768025836965764293 : Int) * 549757835187229845299283361792000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.hi)) = N3.frac (3544145971412036768025836965764293) (549757835187229845299283361792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7088265881020 : Int) * 2748789175936149226496416808960000 ≤ (17720729856507648605565697970477209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2199044681941728592984229160157184 rfl
  have hInt80 : (17720729856507648605565697970477209 : Int) * 1099511627776 < ((7088265881020 : Int)+1) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549744493994420633512187648802815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.lo))) = N3.frac (7088265881020) 1099511627776 := root129_rdn_cert (7088265881020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549757835187229845299283361792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7088265881242 : Int)-1) * 549757835187229845299283361792000 < (3544145971412036768025836965764293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447110391709232393950671423930367 rfl
  have hInt84 : (3544145971412036768025836965764293 : Int) * 1099511627776 ≤ (7088265881242 : Int) * 549757835187229845299283361792000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102647443477997451348611937861632 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.hi))) = N3.frac (7088265881242) 1099511627776 := root129_rup_cert (7088265881242 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082F04.g.lo = N3.frac (1772066470255) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7088265881020 : Int) * 274877906944 = (1772066470255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.lo))) = q11EdgeS000G002082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082F04.g.hi = N3.frac (3544132940621) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7088265881242 : Int) * 549755813888 = (3544132940621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F04AtanValue.hi))) = q11EdgeS000G002082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082F04.l.lo = N3.frac (4249496682573) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249496682573 : Int) * 2199023255552 = (4249496682573 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.lo) = q11EdgeS000G002082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082F04.l.hi = N3.frac (4249496682637) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249496682637 : Int) * 2199023255552 = (4249496682637 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F04LogValue.hi) = q11EdgeS000G002082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082F04.a.lo = N3.frac (1726409768667) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726409768667 : Int) * 1099511627776 = (1726409768667 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082F04AtanValue.lo = q11EdgeS000G002082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082F04.a.hi = N3.frac (1726409768669) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726409768669 : Int) * 1099511627776 = (1726409768669 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082F04AtanValue.hi = q11EdgeS000G002082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082F04_exact : edge (q11EdgeS000G002082X + frequencyEdge 4) q11EdgeS000G002082Y = q11EdgeS000G002082F04 := by
  rw [q11EdgeS000G002082F04U_exact]
  exact q11EdgeS000G002082F04AtU_exact

end Li2Lean.P0.Q11Data
end
