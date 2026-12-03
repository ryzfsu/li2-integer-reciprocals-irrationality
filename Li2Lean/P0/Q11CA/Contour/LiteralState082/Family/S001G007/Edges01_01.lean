/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G007.Coordinates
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
def q11EdgeS001G007082P01U : Rat := ((5076755719980780998567 : Rat) / 2503321172923113102500)
def q11EdgeS001G007082P01LogArgument : Rat := ((25816990047672821601135652476496081656053489 : Rat) / 6266616894805150732129850060007175506250000)
def q11EdgeS001G007082P01AtanArgument : Rat := ((5076755719980780998567 : Rat) / 208665778975000000000)
theorem q11EdgeS001G007082P01U_exact : q11EdgeS001G007082X - pinnedEdge 1 = q11EdgeS001G007082P01U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (12 : Int) * 5006642345846226205000) * (2503321172923113102500 : Int) = (5076755719980780998567 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 1) = N3.frac (5076755719980780998567) (2503321172923113102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P01U = N3.frac (5076755719980780998567) (2503321172923113102500) := rfl
  have hInt9 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076755719980780998567 : Int) * 2503321172923113102500 = (5076755719980780998567 : Int) * 2503321172923113102500 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 1) = q11EdgeS001G007082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P01LogArgument_exact : q11EdgeS001G007082P01U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P01LogArgument := by
  have hBridge1 : q11EdgeS001G007082P01U = N3.frac (5076755719980780998567) (2503321172923113102500) := rfl
  have hInt2 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076755719980780998567 : Int) * (5076755719980780998567 : Int) * (6266616894805150732129850060007175506250000 : Int) = (25773448640357578049085027476496081656053489 : Int) * 2503321172923113102500 * 2503321172923113102500 := rfl
  have hBridge6 : (q11EdgeS001G007082P01U * q11EdgeS001G007082P01U) = N3.frac (25773448640357578049085027476496081656053489) (6266616894805150732129850060007175506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01U ^ 2) = (q11EdgeS001G007082P01U * q11EdgeS001G007082P01U) := pow_two q11EdgeS001G007082P01U
  have hBridge8 : (q11EdgeS001G007082P01U ^ 2) = N3.frac (25773448640357578049085027476496081656053489) (6266616894805150732129850060007175506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt10 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83466311590000000 : Int) * (83466311590000000 : Int) * (1002658703168824117140776009601148081 : Int) = (6966625170438968328100000000000000 : Int) * 1001328469169245241 * 1001328469169245241 := rfl
  have hBridge14 : (q11EdgeS001G007082Y * q11EdgeS001G007082Y) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G007082Y ^ 2) = (q11EdgeS001G007082Y * q11EdgeS001G007082Y) := pow_two q11EdgeS001G007082Y
  have hBridge16 : (q11EdgeS001G007082Y ^ 2) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := hBridge15.trans hBridge14
  have hInt17 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25773448640357578049085027476496081656053489 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 6266616894805150732129850060007175506250000) * (6266616894805150732129850060007175506250000 : Int) = (25816990047672821601135652476496081656053489 : Int) * 6266616894805150732129850060007175506250000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P01U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (25816990047672821601135652476496081656053489) (6266616894805150732129850060007175506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P01LogArgument = N3.frac (25816990047672821601135652476496081656053489) (6266616894805150732129850060007175506250000) := rfl
  have hInt23 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25816990047672821601135652476496081656053489 : Int) * 6266616894805150732129850060007175506250000 = (25816990047672821601135652476496081656053489 : Int) * 6266616894805150732129850060007175506250000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P01U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P01AtanArgument_exact : q11EdgeS001G007082P01U / q11EdgeS001G007082Y = q11EdgeS001G007082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P01U = N3.frac (5076755719980780998567) (2503321172923113102500) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076755719980780998567 : Int) * 1001328469169245241 * (208665778975000000000 : Int) = (5076755719980780998567 : Int) * 2503321172923113102500 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P01U / q11EdgeS001G007082Y) = N3.frac (5076755719980780998567) (208665778975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P01AtanArgument = N3.frac (5076755719980780998567) (208665778975000000000) := rfl
  have hInt10 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076755719980780998567 : Int) * 208665778975000000000 = (5076755719980780998567 : Int) * 208665778975000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P01U / q11EdgeS001G007082Y) = q11EdgeS001G007082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P01LogK : Int := 2
def q11EdgeS001G007082P01LogDown : Rat := ((1132432428377 : Rat) / 1099511627776)
def q11EdgeS001G007082P01LogUp : Rat := ((566216214189 : Rat) / 549755813888)
def q11EdgeS001G007082P01LogY : Rat := ((32920800601 : Rat) / 2231944056153)
theorem q11EdgeS001G007082P01LogK_exact : logRed q11EdgeS001G007082P01LogArgument = q11EdgeS001G007082P01LogK := by
  have hBridge1 : q11EdgeS001G007082P01LogArgument = N3.frac (25816990047672821601135652476496081656053489) (6266616894805150732129850060007175506250000) := rfl
  have hInt2 : (6266616894805150732129850060007175506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2526495089713222972578568726539430671057409 : Int) * 25816990047672821601135652476496081656053489 + (-10408566485162267382883715447506576546785439 : Int) * 6266616894805150732129850060007175506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P01LogArgument.num = (25816990047672821601135652476496081656053489 : Int) ∧ q11EdgeS001G007082P01LogArgument.den = (6266616894805150732129850060007175506250000 : Nat) := N3.canonical hInt2 (2526495089713222972578568726539430671057409) (-10408566485162267382883715447506576546785439) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25816990047672821601135652476496081656053489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25816990047672821601135652476496081656053489 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25816990047672821601135652476496081656053489 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6266616894805150732129850060007175506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6266616894805150732129850060007175506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6266616894805150732129850060007175506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25816990047672821601135652476496081656053489 : Int) * 1 * (25066467579220602928519400240028702025000000 : Int) = (25816990047672821601135652476496081656053489 : Int) * 6266616894805150732129850060007175506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P01LogArgument / pow2z (2 : Int)) = N3.frac (25816990047672821601135652476496081656053489) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25816990047672821601135652476496081656053489 : Int) * 3 ≤ (4 : Int) * 25066467579220602928519400240028702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22814900173863946910670643530626563131839533 rfl
  have hBridge42 : (q11EdgeS001G007082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25066467579220602928519400240028702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25066467579220602928519400240028702024999999 rfl
  have hInt45 : (2 : Int) * 25066467579220602928519400240028702025000000 ≤ (25816990047672821601135652476496081656053489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27318034984577258946368156949430840918160467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25816990047672821601135652476496081656053489 : Int) - (Nat.log2 6266616894805150732129850060007175506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G007082P01LogDown_exact : rdn (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK) = q11EdgeS001G007082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogArgument = N3.frac (25816990047672821601135652476496081656053489) (6266616894805150732129850060007175506250000) := rfl
  have hInt10 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25816990047672821601135652476496081656053489 : Int) * 1 * (25066467579220602928519400240028702025000000 : Int) = (25816990047672821601135652476496081656053489 : Int) * 6266616894805150732129850060007175506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK) = N3.frac (25816990047672821601135652476496081656053489) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25066467579220602928519400240028702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132432428377 : Int) * 25066467579220602928519400240028702025000000 ≤ (25816990047672821601135652476496081656053489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23407920006213701648752608183098091089110464 rfl
  have hInt18 : (25816990047672821601135652476496081656053489 : Int) * 1099511627776 < ((1132432428377 : Int)+1) * 25066467579220602928519400240028702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658547573006901279766792056930610935889535 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK)) = N3.frac (1132432428377) 1099511627776 := root129_rdn_cert (1132432428377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P01LogDown = N3.frac (1132432428377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132432428377 : Int) * 1099511627776 = (1132432428377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK)) = q11EdgeS001G007082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P01LogUp_exact : rup (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK) = q11EdgeS001G007082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogArgument = N3.frac (25816990047672821601135652476496081656053489) (6266616894805150732129850060007175506250000) := rfl
  have hInt10 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25066467579220602928519400240028702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25816990047672821601135652476496081656053489 : Int) * 1 * (25066467579220602928519400240028702025000000 : Int) = (25816990047672821601135652476496081656053489 : Int) * 6266616894805150732129850060007175506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK) = N3.frac (25816990047672821601135652476496081656053489) (25066467579220602928519400240028702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25066467579220602928519400240028702025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132432428378 : Int)-1) * 25066467579220602928519400240028702025000000 < (25816990047672821601135652476496081656053489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23407920006213701648752608183098091089110463 rfl
  have hInt18 : (25816990047672821601135652476496081656053489 : Int) * 1099511627776 ≤ (1132432428378 : Int) * 25066467579220602928519400240028702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1658547573006901279766792056930610935889536 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK)) = N3.frac (1132432428378) 1099511627776 := root129_rup_cert (1132432428378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P01LogUp = N3.frac (566216214189) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132432428378 : Int) * 549755813888 = (566216214189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P01LogArgument / pow2z q11EdgeS001G007082P01LogK)) = q11EdgeS001G007082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P01LogY_exact : logCoordinate q11EdgeS001G007082P01LogDown = q11EdgeS001G007082P01LogY := by
  have hBridge1 : q11EdgeS001G007082P01LogDown = N3.frac (1132432428377) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1132432428377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32920800601 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P01LogDown - (1 : Rat)) = N3.frac (32920800601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1132432428377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231944056153 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P01LogDown + (1 : Rat)) = N3.frac (2231944056153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32920800601 : Int) * 1099511627776 * (2231944056153 : Int) = (32920800601 : Int) * 1099511627776 * (2231944056153 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P01LogDown - (1 : Rat)) / (q11EdgeS001G007082P01LogDown + (1 : Rat))) = N3.frac (32920800601) (2231944056153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P01LogDown = ((q11EdgeS001G007082P01LogDown - (1 : Rat)) / (q11EdgeS001G007082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P01LogDown = N3.frac (32920800601) (2231944056153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt23 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32920800601 : Int) * 2231944056153 = (32920800601 : Int) * 2231944056153 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P01LogDown = q11EdgeS001G007082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P01LogH0 : Rat := ((168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924 : Rat) / 168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695)
def q11EdgeS001G007082P01LogH1 : Rat := ((11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429 : Rat) / 33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855)
def q11EdgeS001G007082P01LogH2 : Rat := ((1360066077324684924530139886763595693943796727039300231081082504634077725344 : Rat) / 6799273612564488290346575544532451334507606797062013801392909939648870021095)
def q11EdgeS001G007082P01LogH3 : Rat := ((39003300470724813094953701538672025572704570674225 : Rat) / 272976904260506432268835400859792555587486489522091)
def q11EdgeS001G007082P01LogH4 : Rat := ((6089674553308184822933812 : Rat) / 54797316967763766188753499)
def q11EdgeS001G007082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P01LogP1 : Rat := ((1083779112210801961201 : Rat) / 4981574269796706017159409)
def q11EdgeS001G007082P01LogP2 : Rat := ((1174577164064434068680993933870187909362401 : Rat) / 24816082205500584751712309169072050507953317229281)
def q11EdgeS001G007082P01LogP3 : Rat := ((1272982196092833835504326058937332428175739153407904160250203601 : Rat) / 123623156592081605279028646264226387900138305401127523661689271629979454929)
def q11EdgeS001G007082P01LogP4 : Rat := ((1379631514341648467316757900299684760800867149438791428803260956226772217950352484801 : Rat) / 615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961)
def q11EdgeS001G007082P01LogP5 : Rat := ((1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001 : Rat) / 3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049)
def q11EdgeS001G007082P01LogP6 : Rat := ((1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201 : Rat) / 15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041)
theorem q11EdgeS001G007082P01LogH6_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 6 0 = q11EdgeS001G007082P01LogH6 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P01LogH5_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 5 1 = q11EdgeS001G007082P01LogH5 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083779112210801961201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4981574269796706017159409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH6)) = q11EdgeS001G007082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 5 0 q11EdgeS001G007082P01LogH6 q11EdgeS001G007082P01LogH5 q11EdgeS001G007082P01LogH6_exact hBridge32
theorem q11EdgeS001G007082P01LogH4_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 4 2 = q11EdgeS001G007082P01LogH4 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH4 = N3.frac (6089674553308184822933812) (54797316967763766188753499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54797316967763766188753499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083779112210801961201 : Int) * (1 : Int) * (54797316967763766188753499 : Int) = (1083779112210801961201 : Int) * 4981574269796706017159409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH5) = N3.frac (1083779112210801961201) (54797316967763766188753499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54797316967763766188753499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54797316967763766188753499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54797316967763766188753499 + (1083779112210801961201 : Int) * 9) * (54797316967763766188753499 : Int) = (6089674553308184822933812 : Int) * 9 * 54797316967763766188753499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH5)) = N3.frac (6089674553308184822933812) (54797316967763766188753499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54797316967763766188753499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54797316967763766188753499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6089674553308184822933812 : Int) * 54797316967763766188753499 = (6089674553308184822933812 : Int) * 54797316967763766188753499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH5)) = q11EdgeS001G007082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 4 1 q11EdgeS001G007082P01LogH5 q11EdgeS001G007082P01LogH4 q11EdgeS001G007082P01LogH5_exact hBridge32
theorem q11EdgeS001G007082P01LogH3_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 3 3 = q11EdgeS001G007082P01LogH3 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH3 = N3.frac (39003300470724813094953701538672025572704570674225) (272976904260506432268835400859792555587486489522091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P01LogH4 = N3.frac (6089674553308184822933812) (54797316967763766188753499) := rfl
  have hInt19 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54797316967763766188753499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272976904260506432268835400859792555587486489522091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083779112210801961201 : Int) * (6089674553308184822933812 : Int) * (272976904260506432268835400859792555587486489522091 : Int) = (6599862081037056548644272987374774492215028212 : Int) * 4981574269796706017159409 * 54797316967763766188753499 := rfl
  have hBridge23 : ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH4) = N3.frac (6599862081037056548644272987374774492215028212) (272976904260506432268835400859792555587486489522091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272976904260506432268835400859792555587486489522091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272976904260506432268835400859792555587486489522091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272976904260506432268835400859792555587486489522091 + (6599862081037056548644272987374774492215028212 : Int) * 7) * (272976904260506432268835400859792555587486489522091 : Int) = (39003300470724813094953701538672025572704570674225 : Int) * 7 * 272976904260506432268835400859792555587486489522091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH4)) = N3.frac (39003300470724813094953701538672025572704570674225) (272976904260506432268835400859792555587486489522091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272976904260506432268835400859792555587486489522091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272976904260506432268835400859792555587486489522091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39003300470724813094953701538672025572704570674225 : Int) * 272976904260506432268835400859792555587486489522091 = (39003300470724813094953701538672025572704570674225 : Int) * 272976904260506432268835400859792555587486489522091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH4)) = q11EdgeS001G007082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 3 2 q11EdgeS001G007082P01LogH4 q11EdgeS001G007082P01LogH3 q11EdgeS001G007082P01LogH4_exact hBridge32
theorem q11EdgeS001G007082P01LogH2_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 2 4 = q11EdgeS001G007082P01LogH2 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH2 = N3.frac (1360066077324684924530139886763595693943796727039300231081082504634077725344) (6799273612564488290346575544532451334507606797062013801392909939648870021095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P01LogH3 = N3.frac (39003300470724813094953701538672025572704570674225) (272976904260506432268835400859792555587486489522091) := rfl
  have hInt19 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272976904260506432268835400859792555587486489522091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1359854722512897658069315108906490266901521359412402760278581987929774004219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083779112210801961201 : Int) * (39003300470724813094953701538672025572704570674225 : Int) * (1359854722512897658069315108906490266901521359412402760278581987929774004219 : Int) = (42270962357453292164955571421085408455073525379494160500103340860744225 : Int) * 4981574269796706017159409 * 272976904260506432268835400859792555587486489522091 := rfl
  have hBridge23 : ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH3) = N3.frac (42270962357453292164955571421085408455073525379494160500103340860744225) (1359854722512897658069315108906490266901521359412402760278581987929774004219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1359854722512897658069315108906490266901521359412402760278581987929774004219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6799273612564488290346575544532451334507606797062013801392909939648870021095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1359854722512897658069315108906490266901521359412402760278581987929774004219 + (42270962357453292164955571421085408455073525379494160500103340860744225 : Int) * 5) * (6799273612564488290346575544532451334507606797062013801392909939648870021095 : Int) = (1360066077324684924530139886763595693943796727039300231081082504634077725344 : Int) * 5 * 1359854722512897658069315108906490266901521359412402760278581987929774004219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH3)) = N3.frac (1360066077324684924530139886763595693943796727039300231081082504634077725344) (6799273612564488290346575544532451334507606797062013801392909939648870021095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6799273612564488290346575544532451334507606797062013801392909939648870021095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6799273612564488290346575544532451334507606797062013801392909939648870021095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1360066077324684924530139886763595693943796727039300231081082504634077725344 : Int) * 6799273612564488290346575544532451334507606797062013801392909939648870021095 = (1360066077324684924530139886763595693943796727039300231081082504634077725344 : Int) * 6799273612564488290346575544532451334507606797062013801392909939648870021095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH3)) = q11EdgeS001G007082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 2 3 q11EdgeS001G007082P01LogH3 q11EdgeS001G007082P01LogH2 q11EdgeS001G007082P01LogH3_exact hBridge32
theorem q11EdgeS001G007082P01LogH1_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 1 5 = q11EdgeS001G007082P01LogH1 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH1 = N3.frac (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429) (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P01LogH2 = N3.frac (1360066077324684924530139886763595693943796727039300231081082504634077725344) (6799273612564488290346575544532451334507606797062013801392909939648870021095) := rfl
  have hInt19 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6799273612564488290346575544532451334507606797062013801392909939648870021095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083779112210801961201 : Int) * (1360066077324684924530139886763595693943796727039300231081082504634077725344 : Int) * (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) = (1474011205830974959650056521052782456674073827673150101870419751785601330539252969888384222378144 : Int) * 4981574269796706017159409 * 6799273612564488290346575544532451334507606797062013801392909939648870021095 := rfl
  have hBridge23 : ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH2) = N3.frac (1474011205830974959650056521052782456674073827673150101870419751785601330539252969888384222378144) (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 + (1474011205830974959650056521052782456674073827673150101870419751785601330539252969888384222378144 : Int) * 3) * (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) = (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429 : Int) * 3 * 33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH2)) = N3.frac (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429) (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429 : Int) * 33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 = (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429 : Int) * 33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH2)) = q11EdgeS001G007082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 1 4 q11EdgeS001G007082P01LogH2 q11EdgeS001G007082P01LogH1 q11EdgeS001G007082P01LogH2_exact hBridge32
theorem q11EdgeS001G007082P01LogH0_exact : hsum (q11EdgeS001G007082P01LogY ^ 2) 0 6 = q11EdgeS001G007082P01LogH0 := by
  have hBridge1 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt2 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge6 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge8 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P01LogH0 = N3.frac (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924) (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P01LogH1 = N3.frac (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429) (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855) := rfl
  have hInt19 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083779112210801961201 : Int) * (11291836171758815031554857341073711272132580239145638600973111727754714494709186985697151767491622429 : Int) * (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) = (12237856181458589243637925366607110556972348665119176373735959573933492048167838769359334198238486152367880612370599377229 : Int) * 4981574269796706017159409 * 33871086481658952169785621853657975469027718495953896352613723924008786680135943198181790149807732855 := rfl
  have hBridge23 : ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH1) = N3.frac (12237856181458589243637925366607110556972348665119176373735959573933492048167838769359334198238486152367880612370599377229) (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 + (12237856181458589243637925366607110556972348665119176373735959573933492048167838769359334198238486152367880612370599377229 : Int) * 1) * (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) = (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924 : Int) * 1 * 168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH1)) = N3.frac (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924) (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924 : Int) * 168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 = (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924 : Int) * 168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P01LogY ^ 2) * q11EdgeS001G007082P01LogH1)) = q11EdgeS001G007082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 0 5 q11EdgeS001G007082P01LogH1 q11EdgeS001G007082P01LogH0 q11EdgeS001G007082P01LogH1_exact hBridge32
theorem q11EdgeS001G007082P01LogP0_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P01LogP0 := by
  have hBridge1 : q11EdgeS001G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P01LogP1_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P01LogP1 := by
  have hBridge1 : q11EdgeS001G007082P01LogP1 = N3.frac (1083779112210801961201) (4981574269796706017159409) := rfl
  have hBridge2 : q11EdgeS001G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt4 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge8 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge10 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1083779112210801961201 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 1 * 4981574269796706017159409 := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogP0 * (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1083779112210801961201 : Int) * 4981574269796706017159409 = (1083779112210801961201 : Int) * 4981574269796706017159409 := rfl
  have hBridge19 : (q11EdgeS001G007082P01LogP0 * (q11EdgeS001G007082P01LogY ^ 2)) = q11EdgeS001G007082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 0 q11EdgeS001G007082P01LogP0 q11EdgeS001G007082P01LogP1 q11EdgeS001G007082P01LogP0_exact hBridge19
theorem q11EdgeS001G007082P01LogP2_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P01LogP2 := by
  have hBridge1 : q11EdgeS001G007082P01LogP2 = N3.frac (1174577164064434068680993933870187909362401) (24816082205500584751712309169072050507953317229281) := rfl
  have hBridge2 : q11EdgeS001G007082P01LogP1 = N3.frac (1083779112210801961201) (4981574269796706017159409) := rfl
  have hBridge3 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt4 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge8 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge10 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge9.trans hBridge8
  have hInt11 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24816082205500584751712309169072050507953317229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1083779112210801961201 : Int) * (1083779112210801961201 : Int) * (24816082205500584751712309169072050507953317229281 : Int) = (1174577164064434068680993933870187909362401 : Int) * 4981574269796706017159409 * 4981574269796706017159409 := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogP1 * (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (1174577164064434068680993933870187909362401) (24816082205500584751712309169072050507953317229281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24816082205500584751712309169072050507953317229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24816082205500584751712309169072050507953317229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1174577164064434068680993933870187909362401 : Int) * 24816082205500584751712309169072050507953317229281 = (1174577164064434068680993933870187909362401 : Int) * 24816082205500584751712309169072050507953317229281 := rfl
  have hBridge19 : (q11EdgeS001G007082P01LogP1 * (q11EdgeS001G007082P01LogY ^ 2)) = q11EdgeS001G007082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 1 q11EdgeS001G007082P01LogP1 q11EdgeS001G007082P01LogP2 q11EdgeS001G007082P01LogP1_exact hBridge19
theorem q11EdgeS001G007082P01LogP3_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P01LogP3 := by
  have hBridge1 : q11EdgeS001G007082P01LogP3 = N3.frac (1272982196092833835504326058937332428175739153407904160250203601) (123623156592081605279028646264226387900138305401127523661689271629979454929) := rfl
  have hBridge2 : q11EdgeS001G007082P01LogP2 = N3.frac (1174577164064434068680993933870187909362401) (24816082205500584751712309169072050507953317229281) := rfl
  have hBridge3 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt4 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge8 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge10 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge9.trans hBridge8
  have hInt11 : (24816082205500584751712309169072050507953317229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123623156592081605279028646264226387900138305401127523661689271629979454929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1174577164064434068680993933870187909362401 : Int) * (1083779112210801961201 : Int) * (123623156592081605279028646264226387900138305401127523661689271629979454929 : Int) = (1272982196092833835504326058937332428175739153407904160250203601 : Int) * 24816082205500584751712309169072050507953317229281 * 4981574269796706017159409 := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogP2 * (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (1272982196092833835504326058937332428175739153407904160250203601) (123623156592081605279028646264226387900138305401127523661689271629979454929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123623156592081605279028646264226387900138305401127523661689271629979454929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123623156592081605279028646264226387900138305401127523661689271629979454929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1272982196092833835504326058937332428175739153407904160250203601 : Int) * 123623156592081605279028646264226387900138305401127523661689271629979454929 = (1272982196092833835504326058937332428175739153407904160250203601 : Int) * 123623156592081605279028646264226387900138305401127523661689271629979454929 := rfl
  have hBridge19 : (q11EdgeS001G007082P01LogP2 * (q11EdgeS001G007082P01LogY ^ 2)) = q11EdgeS001G007082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 2 q11EdgeS001G007082P01LogP2 q11EdgeS001G007082P01LogP3 q11EdgeS001G007082P01LogP2_exact hBridge19
theorem q11EdgeS001G007082P01LogP4_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P01LogP4 := by
  have hBridge1 : q11EdgeS001G007082P01LogP4 = N3.frac (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801) (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961) := rfl
  have hBridge2 : q11EdgeS001G007082P01LogP3 = N3.frac (1272982196092833835504326058937332428175739153407904160250203601) (123623156592081605279028646264226387900138305401127523661689271629979454929) := rfl
  have hBridge3 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt4 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge8 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge10 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge9.trans hBridge8
  have hInt11 : (123623156592081605279028646264226387900138305401127523661689271629979454929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1272982196092833835504326058937332428175739153407904160250203601 : Int) * (1083779112210801961201 : Int) * (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 : Int) = (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801 : Int) * 123623156592081605279028646264226387900138305401127523661689271629979454929 * 4981574269796706017159409 := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogP3 * (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801) (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801 : Int) * 615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 = (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801 : Int) * 615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 := rfl
  have hBridge19 : (q11EdgeS001G007082P01LogP3 * (q11EdgeS001G007082P01LogY ^ 2)) = q11EdgeS001G007082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 3 q11EdgeS001G007082P01LogP3 q11EdgeS001G007082P01LogP4 q11EdgeS001G007082P01LogP3_exact hBridge19
theorem q11EdgeS001G007082P01LogP5_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P01LogP5 := by
  have hBridge1 : q11EdgeS001G007082P01LogP5 = N3.frac (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001) (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049) := rfl
  have hBridge2 : q11EdgeS001G007082P01LogP4 = N3.frac (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801) (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961) := rfl
  have hBridge3 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt4 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge8 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge10 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge9.trans hBridge8
  have hInt11 : (615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1379631514341648467316757900299684760800867149438791428803260956226772217950352484801 : Int) * (1083779112210801961201 : Int) * (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 : Int) = (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001 : Int) * 615837936030162766723374942793781372164140336290070842774794980436523394184289876330578002723776961 * 4981574269796706017159409 := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogP4 * (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001) (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001 : Int) * 3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 = (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001 : Int) * 3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 := rfl
  have hBridge19 : (q11EdgeS001G007082P01LogP4 * (q11EdgeS001G007082P01LogY ^ 2)) = q11EdgeS001G007082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 4 q11EdgeS001G007082P01LogP4 q11EdgeS001G007082P01LogP5 q11EdgeS001G007082P01LogP4_exact hBridge19
theorem q11EdgeS001G007082P01LogP6_exact : (q11EdgeS001G007082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P01LogP6 := by
  have hBridge1 : q11EdgeS001G007082P01LogP6 = N3.frac (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201) (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041) := rfl
  have hBridge2 : q11EdgeS001G007082P01LogP5 = N3.frac (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001) (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049) := rfl
  have hBridge3 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hInt4 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge8 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge10 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge9.trans hBridge8
  have hInt11 : (3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1495215817791236069482641955171465199416780581267620035584760961542638434953297672510456196957294344206001 : Int) * (1083779112210801961201 : Int) * (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 : Int) = (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201 : Int) * 3067842416492568635821275935143360664735837229409124642864079580955547368116065459709891825354460064166473111630868898576049 * 4981574269796706017159409 := rfl
  have hBridge15 : (q11EdgeS001G007082P01LogP5 * (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201) (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201 : Int) * 15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 = (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201 : Int) * 15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 := rfl
  have hBridge19 : (q11EdgeS001G007082P01LogP5 * (q11EdgeS001G007082P01LogY ^ 2)) = q11EdgeS001G007082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01LogY ^ 2) 5 q11EdgeS001G007082P01LogP5 q11EdgeS001G007082P01LogP6 q11EdgeS001G007082P01LogP5_exact hBridge19
def q11EdgeS001G007082P01LogPositive : QI := ⟨((778342173183 : Rat) / 549755813888), ((1520199557 : Rat) / 1073741824)⟩
theorem q11EdgeS001G007082P01LogPositive_exact : logPos q11EdgeS001G007082P01LogArgument q11EdgeS001G007082P01LogK = q11EdgeS001G007082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P01LogArgument q11EdgeS001G007082P01LogK q11EdgeS001G007082P01LogDown q11EdgeS001G007082P01LogUp q11EdgeS001G007082P01LogY q11EdgeS001G007082P01LogH0 q11EdgeS001G007082P01LogP6 q11EdgeS001G007082P01LogPositive
    q11EdgeS001G007082P01LogDown_exact q11EdgeS001G007082P01LogUp_exact q11EdgeS001G007082P01LogY_exact q11EdgeS001G007082P01LogH0_exact q11EdgeS001G007082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01LogDown = N3.frac (1132432428377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P01LogUp = N3.frac (566216214189) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G007082P01LogY = N3.frac (32920800601) (2231944056153) := rfl
  have hBridge7 : q11EdgeS001G007082P01LogH0 = N3.frac (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924) (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695) := rfl
  have hBridge8 : q11EdgeS001G007082P01LogP6 = N3.frac (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201) (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1132432428377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132432428376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231944056153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231944056152 rfl
  have hInt15 : (0 : Int) * 2231944056153 ≤ (32920800601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32920800601 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G007082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32920800601 : Int) * (168743570763272733559413814358251443671028019966166974533898112912129038738431768122813409728693542015308389020310160021059924 : Int) * (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) = (5555173445798435035689663168932826556114296885990029734901904690430383518689716833815008340807233604922383164460168517227715718676214324 : Int) * 2231944056153 * 168731332907091274970170176432884836560471047617501855357524376952555105246383600284044050394495303529156021139697789421682695 := rfl
  have hBridge21 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0) = N3.frac (5555173445798435035689663168932826556114296885990029734901904690430383518689716833815008340807233604922383164460168517227715718676214324) (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5555173445798435035689663168932826556114296885990029734901904690430383518689716833815008340807233604922383164460168517227715718676214324 : Int) * (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) = (11110346891596870071379326337865653112228593771980059469803809380860767037379433667630016681614467209844766328920337034455431437352428648 : Int) * 1 * 376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) = N3.frac (11110346891596870071379326337865653112228593771980059469803809380860767037379433667630016681614467209844766328920337034455431437352428648) (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34110097603621253685734792685608997895838019347873545844801864657603671909622594683447388020584311630306845769566021957490892789328719151612989638842075012737273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32920800601 : Int) * (1620483671569334055575417629026585991139851364534842984440167701771895852732725433457245446060826357784003685452362161953367201 : Int) * (34110097603621253685734792685608997895838019347873545844801864657603671909622594683447388020584311630306845769566021957490892789328719151612989638842075012737273 : Int) = (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * 2231944056153 * 15282684845790329658840191040974034461448433398938174611113247339432124667326105959237579478479975830585697022276265473332555684768847150639942395041 := rfl
  have hBridge31 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) = N3.frac (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801) (34110097603621253685734792685608997895838019347873545844801864657603671909622594683447388020584311630306845769566021957490892789328719151612989638842075012737273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231944056153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32920800601 : Int) * (32920800601 : Int) * (4981574269796706017159409 : Int) = (1083779112210801961201 : Int) * 2231944056153 * 2231944056153 := rfl
  have hBridge36 : (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) = N3.frac (1083779112210801961201) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G007082P01LogY ^ 2) = (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogY) := pow_two q11EdgeS001G007082P01LogY
  have hBridge38 : (q11EdgeS001G007082P01LogY ^ 2) = N3.frac (1083779112210801961201) (4981574269796706017159409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4981574269796706017159409 - (1083779112210801961201 : Int) * 1) * (4981574269796706017159409 : Int) = (4980490490684495215198208 : Int) * 1 * 4981574269796706017159409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2)) = N3.frac (4980490490684495215198208) (4981574269796706017159409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34110097603621253685734792685608997895838019347873545844801864657603671909622594683447388020584311630306845769566021957490892789328719151612989638842075012737273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4981574269796706017159409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34102676694226725061753730138103945889985283108546759420369387692673074745474448712338088517906576394759112207645868290300420642320927071047676888378656346341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4980490490684495215198208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * 4981574269796706017159409 * (34102676694226725061753730138103945889985283108546759420369387692673074745474448712338088517906576394759112207645868290300420642320927071047676888378656346341376 : Int) = (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * 34110097603621253685734792685608997895838019347873545844801864657603671909622594683447388020584311630306845769566021957490892789328719151612989638842075012737273 * (4980490490684495215198208 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))) = N3.frac (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801) (34102676694226725061753730138103945889985283108546759420369387692673074745474448712338088517906576394759112207645868290300420642320927071047676888378656346341376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34102676694226725061753730138103945889985283108546759420369387692673074745474448712338088517906576394759112207645868290300420642320927071047676888378656346341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * (17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 : Int) = (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * 1 * 34102676694226725061753730138103945889985283108546759420369387692673074745474448712338088517906576394759112207645868290300420642320927071047676888378656346341376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2)))) = N3.frac (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801) (17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G007082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G007082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G007082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G007082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((566216214189 : Int) * 1099511627776 - (1132432428377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G007082P01LogUp - q11EdgeS001G007082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132432428377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132432428377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1132432428377 : Int) = (1 : Int) * 1099511627776 * (1132432428377 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G007082P01LogUp - q11EdgeS001G007082P01LogDown) / q11EdgeS001G007082P01LogDown) = N3.frac (1) (1132432428377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (312607869697078313066075859599286170658198428495011961353386053849503185166849113196432478080810283618625195236753792661087189221275164817937038143471016508129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11110346891596870071379326337865653112228593771980059469803809380860767037379433667630016681614467209844766328920337034455431437352428648 : Int) * 17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 - (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * 376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335) * (312607869697078313066075859599286170658198428495011961353386053849503185166849113196432478080810283618625195236753792661087189221275164817937038143471016508129280 : Int) = (9222496173634041931792471446615120304713830850499474527862406872343362859157514855929494114536145093622325117324966852528244785620715312501202984131392917300779 : Int) * 376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 * 17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) = N3.frac (9222496173634041931792471446615120304713830850499474527862406872343362859157514855929494114536145093622325117324966852528244785620715312501202984131392917300779) (312607869697078313066075859599286170658198428495011961353386053849503185166849113196432478080810283618625195236753792661087189221275164817937038143471016508129280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G007082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (312607869697078313066075859599286170658198428495011961353386053849503185166849113196432478080810283618625195236753792661087189221275164817937038143471016508129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29812609643657523447616182289055459085292666291714855323160748848867720143017684287684676940995243417608756564784411684139937326552883607667640508982755328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9222496173634041931792471446615120304713830850499474527862406872343362859157514855929494114536145093622325117324966852528244785620715312501202984131392917300779 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 312607869697078313066075859599286170658198428495011961353386053849503185166849113196432478080810283618625195236753792661087189221275164817937038143471016508129280) * (29812609643657523447616182289055459085292666291714855323160748848867720143017684287684676940995243417608756564784411684139937326552883607667640508982755328000000000000000000000 : Int) = (42208578412665866514305802448519313912659157653528768145317526331791068769914767207250800468277354162515410748457797724647052829346535518257259815605639316151439015282891194427 : Int) * 312607869697078313066075859599286170658198428495011961353386053849503185166849113196432478080810283618625195236753792661087189221275164817937038143471016508129280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogK : Rat) * L2.lo)) = N3.frac (42208578412665866514305802448519313912659157653528768145317526331791068769914767207250800468277354162515410748457797724647052829346535518257259815605639316151439015282891194427) (29812609643657523447616182289055459085292666291714855323160748848867720143017684287684676940995243417608756564784411684139937326552883607667640508982755328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11110346891596870071379326337865653112228593771980059469803809380860767037379433667630016681614467209844766328920337034455431437352428648 : Int) * 17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 + (53347619828910419189956976082484427142094999476629329007598506525033017753552914942127271388483765441892269556226339218104070284654487801 : Int) * 376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335) * (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 : Int) = (27667488520902125795383282578026541060252387818867496870572851066972517803663380403506235975561326101510609351827633771783342506513330834817600400125490745560447 : Int) * 376598895568755465353917867668284630887906219283728297919676071884059990840861223252548720763616987542173385519319697970438130404828372335 * 17051338347113362530876865069051972944992641554273379710184693846336537372737224356169044258953288197379556103822934145150210321160463535523838444189328173170688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) = N3.frac (27667488520902125795383282578026541060252387818867496870572851066972517803663380403506235975561326101510609351827633771783342506513330834817600400125490745560447) (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132432428377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27667488520902125795383282578026541060252387818867496870572851066972517803663380403506235975561326101510609351827633771783342506513330834817600400125490745560447 : Int) * 1132432428377 + (1 : Int) * 937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840) * (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 : Int) = (27667488521730275524754174888102106273490321011101987061287023270244071628255141178860377924665582871725711359207434916905686482936565059396222403157419657514367 : Int) * 937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 * 1132432428377 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogUp - q11EdgeS001G007082P01LogDown) / q11EdgeS001G007082P01LogDown)) = N3.frac (27667488521730275524754174888102106273490321011101987061287023270244071628255141178860377924665582871725711359207434916905686482936565059396222403157419657514367) (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G007082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89437828930972570342848546867166377255877998875144565969482246546603160429053052863054030822985730252826269694353235052419811979658650823002921526948265984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27667488521730275524754174888102106273490321011101987061287023270244071628255141178860377924665582871725711359207434916905686482936565059396222403157419657514367 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840) * (89437828930972570342848546867166377255877998875144565969482246546603160429053052863054030822985730252826269694353235052419811979658650823002921526948265984000000000000000000000 : Int) = (126625735238076578055800823308391271438232417153205559549711523814268932973229152785060441517523774129815112219330206610547823460106003447115218223414026016397856877855206833999 : Int) * 937823609091234939198227578797858511974595285485035884060158161548509555500547339589297434242430850855875585710261377983261567663825494453811114430413049524387840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogUp - q11EdgeS001G007082P01LogDown) / q11EdgeS001G007082P01LogDown)) + ((q11EdgeS001G007082P01LogK : Rat) * L2.hi)) = N3.frac (126625735238076578055800823308391271438232417153205559549711523814268932973229152785060441517523774129815112219330206610547823460106003447115218223414026016397856877855206833999) (89437828930972570342848546867166377255877998875144565969482246546603160429053052863054030822985730252826269694353235052419811979658650823002921526948265984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29812609643657523447616182289055459085292666291714855323160748848867720143017684287684676940995243417608756564784411684139937326552883607667640508982755328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556684346366 : Int) * 29812609643657523447616182289055459085292666291714855323160748848867720143017684287684676940995243417608756564784411684139937326552883607667640508982755328000000000000000000000 ≤ (42208578412665866514305802448519313912659157653528768145317526331791068769914767207250800468277354162515410748457797724647052829346535518257259815605639316151439015282891194427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19461081127188473330754279369723454172923853915423866502606430717647804671063545347563876810417326952646221635598505414694495330662555090626062453428261370486238307927669604352 rfl
  have hInt114 : (42208578412665866514305802448519313912659157653528768145317526331791068769914767207250800468277354162515410748457797724647052829346535518257259815605639316151439015282891194427 : Int) * 1099511627776 < ((1556684346366 : Int)+1) * 29812609643657523447616182289055459085292666291714855323160748848867720143017684287684676940995243417608756564784411684139937326552883607667640508982755328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10351528516469050116861902919332004912368812376290988820554318131219915471954138940120800130577916464962534929185906269445441995890328517041578055554493957513761692072330395647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogK : Rat) * L2.lo))) = N3.frac (1556684346366) 1099511627776 := root129_rdn_cert (1556684346366 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89437828930972570342848546867166377255877998875144565969482246546603160429053052863054030822985730252826269694353235052419811979658650823002921526948265984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556684346368 : Int)-1) * 89437828930972570342848546867166377255877998875144565969482246546603160429053052863054030822985730252826269694353235052419811979658650823002921526948265984000000000000000000000 < (126625735238076578055800823308391271438232417153205559549711523814268932973229152785060441517523774129815112219330206610547823460106003447115218223414026016397856877855206833999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55783207710365322259590946955403836681728838000836505442538992184934336870047972393603944262932676638736824421785070479069291464131214938559571752120403680455673687399909556223 rfl
  have hInt118 : (126625735238076578055800823308391271438232417153205559549711523814268932973229152785060441517523774129815112219330206610547823460106003447115218223414026016397856877855206833999 : Int) * 1099511627776 ≤ (1556684346368 : Int) * 89437828930972570342848546867166377255877998875144565969482246546603160429053052863054030822985730252826269694353235052419811979658650823002921526948265984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33654621220607248083257599911762540574149160874308060526943254361668823559005080469450086560053053614089445272568164573350520515527435884443349774827862303544326312600090443776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogUp - q11EdgeS001G007082P01LogDown) / q11EdgeS001G007082P01LogDown)) + ((q11EdgeS001G007082P01LogK : Rat) * L2.hi))) = N3.frac (1556684346368) 1099511627776 := root129_rup_cert (1556684346368 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G007082P01LogPositive.lo = N3.frac (778342173183) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G007082P01LogPositive.hi = N3.frac (1520199557) (1073741824) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556684346366 : Int) * 549755813888 = (778342173183 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogK : Rat) * L2.lo))) = q11EdgeS001G007082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556684346368 : Int) * 1073741824 = (1520199557 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P01LogY * q11EdgeS001G007082P01LogP6) / ((1 : Rat) - (q11EdgeS001G007082P01LogY ^ 2))))) + ((q11EdgeS001G007082P01LogUp - q11EdgeS001G007082P01LogDown) / q11EdgeS001G007082P01LogDown)) + ((q11EdgeS001G007082P01LogK : Rat) * L2.hi))) = q11EdgeS001G007082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G007082P01LogValue : QI := ⟨((778342173183 : Rat) / 549755813888), ((1520199557 : Rat) / 1073741824)⟩
theorem q11EdgeS001G007082P01LogValue_exact : logI q11EdgeS001G007082P01LogArgument = q11EdgeS001G007082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P01LogArgument q11EdgeS001G007082P01LogK q11EdgeS001G007082P01LogPositive q11EdgeS001G007082P01LogValue q11EdgeS001G007082P01LogK_exact q11EdgeS001G007082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01LogArgument = N3.frac (25816990047672821601135652476496081656053489) (6266616894805150732129850060007175506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6266616894805150732129850060007175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6266616894805150732129850060007175506249999 rfl
  have hInt7 : (0 : Int) * 6266616894805150732129850060007175506250000 < (25816990047672821601135652476496081656053489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25816990047672821601135652476496081656053488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P01LogPositive.lo = N3.frac (778342173183) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G007082P01LogPositive.hi = N3.frac (1520199557) (1073741824) := rfl
  have hBridge11 : q11EdgeS001G007082P01LogValue.lo = N3.frac (778342173183) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G007082P01LogValue.hi = N3.frac (1520199557) (1073741824) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778342173183 : Int) * 549755813888 = (778342173183 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G007082P01LogPositive.lo = q11EdgeS001G007082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1520199557 : Int) * 1073741824 = (1520199557 : Int) * 1073741824 := rfl
  have hBridge20 : q11EdgeS001G007082P01LogPositive.hi = q11EdgeS001G007082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P01AtanMagnitude : Rat := ((5076755719980780998567 : Rat) / 208665778975000000000)
def q11EdgeS001G007082P01AtanReduced : Rat := ((208665778975000000000 : Rat) / 5076755719980780998567)
def q11EdgeS001G007082P01AtanRatio : Rat := ((208665778975000000000 : Rat) / 5076755719980780998567)
def q11EdgeS001G007082P01AtanDown : Rat := ((22596168001 : Rat) / 549755813888)
def q11EdgeS001G007082P01AtanUp : Rat := ((45192336003 : Rat) / 1099511627776)
def q11EdgeS001G007082P01AtanIndex : Nat := 0
theorem q11EdgeS001G007082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P01AtanArgument = q11EdgeS001G007082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P01AtanArgument = N3.frac (5076755719980780998567) (208665778975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt5 : (0 : Int) * 208665778975000000000 ≤ (5076755719980780998567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076755719980780998567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P01AtanMagnitude = N3.frac (5076755719980780998567) (208665778975000000000) := rfl
  have hInt8 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076755719980780998567 : Int) * 208665778975000000000 = (5076755719980780998567 : Int) * 208665778975000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P01AtanArgument = q11EdgeS001G007082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P01AtanMagnitude = q11EdgeS001G007082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P01AtanMagnitude = N3.frac (5076755719980780998567) (208665778975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt5 : (1 : Int) * 208665778975000000000 < (5076755719980780998567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4868089941005780998566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 208665778975000000000 * (5076755719980780998567 : Int) = (208665778975000000000 : Int) * 1 * (5076755719980780998567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P01AtanMagnitude) = N3.frac (208665778975000000000) (5076755719980780998567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P01AtanReduced = N3.frac (208665778975000000000) (5076755719980780998567) := rfl
  have hInt14 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (208665778975000000000 : Int) * 5076755719980780998567 = (208665778975000000000 : Int) * 5076755719980780998567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P01AtanMagnitude) = q11EdgeS001G007082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P01AtanIndex_exact : atIdx q11EdgeS001G007082P01AtanReduced = q11EdgeS001G007082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P01AtanReduced = N3.frac (208665778975000000000) (5076755719980780998567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5076755719980780998567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5076755719980780998566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (208665778975000000000 : Int) * 8 < (1 : Int) * 5076755719980780998567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3407429488180780998566 rfl
  have hBridge13 : q11EdgeS001G007082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P01AtanIndex]
theorem q11EdgeS001G007082P01AtanRatio_exact : (q11EdgeS001G007082P01AtanReduced - (q11EdgeS001G007082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P01AtanReduced * ((q11EdgeS001G007082P01AtanIndex : Rat) / 4)) = q11EdgeS001G007082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P01AtanReduced = N3.frac (208665778975000000000) (5076755719980780998567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((208665778975000000000 : Int) * 1 - (0 : Int) * 5076755719980780998567) * (5076755719980780998567 : Int) = (208665778975000000000 : Int) * 5076755719980780998567 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P01AtanReduced - ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (208665778975000000000) (5076755719980780998567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208665778975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5076755719980780998567 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P01AtanReduced * ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P01AtanReduced * ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (208665778975000000000 : Int) * 1 * (5076755719980780998567 : Int) = (208665778975000000000 : Int) * 5076755719980780998567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P01AtanReduced - ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P01AtanReduced * ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (208665778975000000000) (5076755719980780998567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P01AtanRatio = N3.frac (208665778975000000000) (5076755719980780998567) := rfl
  have hInt35 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5076755719980780998567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (208665778975000000000 : Int) * 5076755719980780998567 = (208665778975000000000 : Int) * 5076755719980780998567 := rfl
  have hBridge38 : ((q11EdgeS001G007082P01AtanReduced - ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P01AtanReduced * ((q11EdgeS001G007082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P01AtanDown_exact : rdn q11EdgeS001G007082P01AtanRatio = q11EdgeS001G007082P01AtanDown := by
  have hBridge1 : q11EdgeS001G007082P01AtanRatio = N3.frac (208665778975000000000) (5076755719980780998567) := rfl
  have hInt2 : 0 < (5076755719980780998567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45192336002 : Int) * 5076755719980780998567 ≤ (208665778975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4502406939983055490866 rfl
  have hInt4 : (208665778975000000000 : Int) * 1099511627776 < ((45192336002 : Int)+1) * 5076755719980780998567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574348779997725507700 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P01AtanRatio) = N3.frac (45192336002) 1099511627776 := root129_rdn_cert (45192336002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45192336002 : Int) * 549755813888 = (22596168001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P01AtanRatio) = q11EdgeS001G007082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P01AtanUp_exact : rup q11EdgeS001G007082P01AtanRatio = q11EdgeS001G007082P01AtanUp := by
  have hBridge1 : q11EdgeS001G007082P01AtanRatio = N3.frac (208665778975000000000) (5076755719980780998567) := rfl
  have hInt2 : 0 < (5076755719980780998567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45192336003 : Int)-1) * 5076755719980780998567 < (208665778975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4502406939983055490865 rfl
  have hInt4 : (208665778975000000000 : Int) * 1099511627776 ≤ (45192336003 : Int) * 5076755719980780998567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574348779997725507701 rfl
  have hBridge5 : (rup q11EdgeS001G007082P01AtanRatio) = N3.frac (45192336003) 1099511627776 := root129_rup_cert (45192336003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P01AtanUp = N3.frac (45192336003) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45192336003 : Int) * 1099511627776 = (45192336003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P01AtanRatio) = q11EdgeS001G007082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P01AtanH0 : Rat := ((793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G007082P01AtanH1 : Rat := ((875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G007082P01AtanH2 : Rat := ((1737144079807559741748641623466460127824418954626370851757640367117700847 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G007082P01AtanH3 : Rat := ((821015956334716875116035757264665654608674680349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G007082P01AtanH4 : Rat := ((301813702060478680310725 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G007082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P01AtanP1 : Rat := ((510586808329416336001 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G007082P01AtanP2 : Rat := ((260698888840020135112127272040323728672001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G007082P01AtanP3 : Rat := ((133109413587851176203841207884518475165605883787837038937008001 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G007082P01AtanP4 : Rat := ((67963910642421174948316497664568331855170208010496064867615312916557155531041344001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G007082P01AtanP5 : Rat := ((34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G007082P01AtanP6 : Rat := ((17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G007082P01AtanH6_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 6 0 = q11EdgeS001G007082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P01AtanH5_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 5 1 = q11EdgeS001G007082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-510586808329416336001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH6)) = q11EdgeS001G007082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P01AtanDown ^ 2) 5 0 q11EdgeS001G007082P01AtanH6 q11EdgeS001G007082P01AtanH5 q11EdgeS001G007082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a38d681428b06fdb : q11EdgeS001G007082P01AtanH4 = N3.frac (301813702060478680310725) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanH4_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 4 2 = q11EdgeS001G007082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH4 = N3.frac (301813702060478680310725) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a38d681428b06fdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-510586808329416336001 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-46416982575401485091 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH5) = N3.frac (-46416982575401485091) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-46416982575401485091 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301813702060478680310725 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH5)) = N3.frac (301813702060478680310725) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301813702060478680310725 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301813702060478680310725 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH5)) = q11EdgeS001G007082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P01AtanDown ^ 2) 4 1 q11EdgeS001G007082P01AtanH5 q11EdgeS001G007082P01AtanH4 q11EdgeS001G007082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c44eb5ae3407a54e : q11EdgeS001G007082P01AtanH3 = N3.frac (821015956334716875116035757264665654608674680349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanH3_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 3 3 = q11EdgeS001G007082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH3 = N3.frac (821015956334716875116035757264665654608674680349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c44eb5ae3407a54e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P01AtanH4 = N3.frac (301813702060478680310725) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a38d681428b06fdb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-510586808329416336001 : Int) * (301813702060478680310725 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-154102094845145196219565876891934849683910725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH4) = N3.frac (-154102094845145196219565876891934849683910725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-154102094845145196219565876891934849683910725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821015956334716875116035757264665654608674680349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH4)) = N3.frac (821015956334716875116035757264665654608674680349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821015956334716875116035757264665654608674680349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821015956334716875116035757264665654608674680349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH4)) = q11EdgeS001G007082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P01AtanDown ^ 2) 3 2 q11EdgeS001G007082P01AtanH4 q11EdgeS001G007082P01AtanH3 q11EdgeS001G007082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa1135794e80628c : q11EdgeS001G007082P01AtanH2 = N3.frac (1737144079807559741748641623466460127824418954626370851757640367117700847) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanH2_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 2 4 = q11EdgeS001G007082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH2 = N3.frac (1737144079807559741748641623466460127824418954626370851757640367117700847) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa1135794e80628c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P01AtanH3 = N3.frac (821015956334716875116035757264665654608674680349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c44eb5ae3407a54e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-510586808329416336001 : Int) * (821015956334716875116035757264665654608674680349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-419199916732466536983370765470057238652101272113312028663147455944349 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH3) = N3.frac (-419199916732466536983370765470057238652101272113312028663147455944349) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-419199916732466536983370765470057238652101272113312028663147455944349 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737144079807559741748641623466460127824418954626370851757640367117700847 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH3)) = N3.frac (1737144079807559741748641623466460127824418954626370851757640367117700847) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737144079807559741748641623466460127824418954626370851757640367117700847 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737144079807559741748641623466460127824418954626370851757640367117700847 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH3)) = q11EdgeS001G007082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P01AtanDown ^ 2) 2 3 q11EdgeS001G007082P01AtanH3 q11EdgeS001G007082P01AtanH2 q11EdgeS001G007082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d369f0660e328479 : q11EdgeS001G007082P01AtanH1 = N3.frac (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanH1_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 1 5 = q11EdgeS001G007082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH1 = N3.frac (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d369f0660e328479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P01AtanH2 = N3.frac (1737144079807559741748641623466460127824418954626370851757640367117700847) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa1135794e80628c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-510586808329416336001 : Int) * (1737144079807559741748641623466460127824418954626370851757640367117700847 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-886962851317282820684778324169429088046303614318853729312968538576402456361991910129954292847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH2) = N3.frac (-886962851317282820684778324169429088046303614318853729312968538576402456361991910129954292847) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-886962851317282820684778324169429088046303614318853729312968538576402456361991910129954292847 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH2)) = N3.frac (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH2)) = q11EdgeS001G007082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P01AtanDown ^ 2) 1 4 q11EdgeS001G007082P01AtanH2 q11EdgeS001G007082P01AtanH1 q11EdgeS001G007082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b95c6ba7b5a302c : q11EdgeS001G007082P01AtanH0 = N3.frac (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanH0_exact : hsum (-q11EdgeS001G007082P01AtanDown ^ 2) 0 6 = q11EdgeS001G007082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge8 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (-510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P01AtanH0 = N3.frac (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b95c6ba7b5a302c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P01AtanH1 = N3.frac (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d369f0660e328479
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-510586808329416336001 : Int) * (875201469850618493161648343346935930416969223133527008944278315919755906945853858685225589177233 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-446866325136241194710056268469001924771089684042043202918476390455680670670109289736952294764417388521154575067465233 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH1) = N3.frac (-446866325136241194710056268469001924771089684042043202918476390455680670670109289736952294764417388521154575067465233) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-446866325136241194710056268469001924771089684042043202918476390455680670670109289736952294764417388521154575067465233 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH1)) = N3.frac (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P01AtanDown ^ 2)) * q11EdgeS001G007082P01AtanH1)) = q11EdgeS001G007082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P01AtanDown ^ 2) 0 5 q11EdgeS001G007082P01AtanH1 q11EdgeS001G007082P01AtanH0 q11EdgeS001G007082P01AtanH1_exact hBridge33
theorem q11EdgeS001G007082P01AtanP0_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5a2424d73c44f66 : q11EdgeS001G007082P01AtanP1 = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanP1_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP1 = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5a2424d73c44f66
  have hBridge2 : q11EdgeS001G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge10 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (510586808329416336001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01AtanP0 * (q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510586808329416336001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (510586808329416336001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P01AtanP0 * (q11EdgeS001G007082P01AtanDown ^ 2)) = q11EdgeS001G007082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01AtanDown ^ 2) 0 q11EdgeS001G007082P01AtanP0 q11EdgeS001G007082P01AtanP1 q11EdgeS001G007082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e28ac15060dde8f7 : q11EdgeS001G007082P01AtanP2 = N3.frac (260698888840020135112127272040323728672001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanP2_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP2 = N3.frac (260698888840020135112127272040323728672001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e28ac15060dde8f7
  have hBridge2 : q11EdgeS001G007082P01AtanP1 = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f5a2424d73c44f66
  have hBridge3 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge10 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510586808329416336001 : Int) * (510586808329416336001 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (260698888840020135112127272040323728672001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01AtanP1 * (q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (260698888840020135112127272040323728672001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260698888840020135112127272040323728672001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (260698888840020135112127272040323728672001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P01AtanP1 * (q11EdgeS001G007082P01AtanDown ^ 2)) = q11EdgeS001G007082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01AtanDown ^ 2) 1 q11EdgeS001G007082P01AtanP1 q11EdgeS001G007082P01AtanP2 q11EdgeS001G007082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_262605737609fd22 : q11EdgeS001G007082P01AtanP3 = N3.frac (133109413587851176203841207884518475165605883787837038937008001) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanP3_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP3 = N3.frac (133109413587851176203841207884518475165605883787837038937008001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_262605737609fd22
  have hBridge2 : q11EdgeS001G007082P01AtanP2 = N3.frac (260698888840020135112127272040323728672001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e28ac15060dde8f7
  have hBridge3 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge10 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260698888840020135112127272040323728672001 : Int) * (510586808329416336001 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (133109413587851176203841207884518475165605883787837038937008001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01AtanP2 * (q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (133109413587851176203841207884518475165605883787837038937008001) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133109413587851176203841207884518475165605883787837038937008001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (133109413587851176203841207884518475165605883787837038937008001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P01AtanP2 * (q11EdgeS001G007082P01AtanDown ^ 2)) = q11EdgeS001G007082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01AtanDown ^ 2) 2 q11EdgeS001G007082P01AtanP2 q11EdgeS001G007082P01AtanP3 q11EdgeS001G007082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_412911acae50359b : q11EdgeS001G007082P01AtanP4 = N3.frac (67963910642421174948316497664568331855170208010496064867615312916557155531041344001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanP4_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP4 = N3.frac (67963910642421174948316497664568331855170208010496064867615312916557155531041344001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_412911acae50359b
  have hBridge2 : q11EdgeS001G007082P01AtanP3 = N3.frac (133109413587851176203841207884518475165605883787837038937008001) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_262605737609fd22
  have hBridge3 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge10 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133109413587851176203841207884518475165605883787837038937008001 : Int) * (510586808329416336001 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (67963910642421174948316497664568331855170208010496064867615312916557155531041344001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01AtanP3 * (q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (67963910642421174948316497664568331855170208010496064867615312916557155531041344001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67963910642421174948316497664568331855170208010496064867615312916557155531041344001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (67963910642421174948316497664568331855170208010496064867615312916557155531041344001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P01AtanP3 * (q11EdgeS001G007082P01AtanDown ^ 2)) = q11EdgeS001G007082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01AtanDown ^ 2) 3 q11EdgeS001G007082P01AtanP3 q11EdgeS001G007082P01AtanP4 q11EdgeS001G007082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ad2e35bc4ca4000 : q11EdgeS001G007082P01AtanP5 = N3.frac (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanP5_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP5 = N3.frac (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ad2e35bc4ca4000
  have hBridge2 : q11EdgeS001G007082P01AtanP4 = N3.frac (67963910642421174948316497664568331855170208010496064867615312916557155531041344001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_412911acae50359b
  have hBridge3 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge10 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67963910642421174948316497664568331855170208010496064867615312916557155531041344001 : Int) * (510586808329416336001 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01AtanP4 * (q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P01AtanP4 * (q11EdgeS001G007082P01AtanDown ^ 2)) = q11EdgeS001G007082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01AtanDown ^ 2) 4 q11EdgeS001G007082P01AtanP4 q11EdgeS001G007082P01AtanP5 q11EdgeS001G007082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_667ba69e475a0781 : q11EdgeS001G007082P01AtanP6 = N3.frac (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanP6_exact : (q11EdgeS001G007082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P01AtanP6 = N3.frac (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_667ba69e475a0781
  have hBridge2 : q11EdgeS001G007082P01AtanP5 = N3.frac (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ad2e35bc4ca4000
  have hBridge3 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22596168001 : Int) * (22596168001 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (510586808329416336001 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P01AtanDown ^ 2) = (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanDown) := pow_two q11EdgeS001G007082P01AtanDown
  have hBridge10 : (q11EdgeS001G007082P01AtanDown ^ 2) = N3.frac (510586808329416336001) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34701476216499479532596239047223230463779048203802037168347278633104745895487291972034869768856041680001 : Int) * (510586808329416336001 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P01AtanP5 * (q11EdgeS001G007082P01AtanDown ^ 2)) = N3.frac (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P01AtanP5 * (q11EdgeS001G007082P01AtanDown ^ 2)) = q11EdgeS001G007082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P01AtanDown ^ 2) 5 q11EdgeS001G007082P01AtanP5 q11EdgeS001G007082P01AtanP6 q11EdgeS001G007082P01AtanP5_exact hBridge19
def q11EdgeS001G007082P01AtanSeries : QI := ⟨((70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Rat) / (4095 * 2 ^ 507)), ((70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G007082P01AtanShifted : QI := ⟨((70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Rat) / (4095 * 2 ^ 507)), ((70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G007082P01AtanPositive : QI := ⟨((50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361 : Rat) / (78105926513671875 * 2 ^ 507)), ((50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G007082P01AtanValue : QI := ⟨((1681941913571 : Rat) / 1099511627776), ((1681941913573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81d2b475d51eebbf : q11EdgeS001G007082P01AtanSeries.lo = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f90184d0217efec6 : q11EdgeS001G007082P01AtanSeries.hi = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanSeries_exact : atser q11EdgeS001G007082P01AtanRatio = q11EdgeS001G007082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P01AtanRatio q11EdgeS001G007082P01AtanDown q11EdgeS001G007082P01AtanUp q11EdgeS001G007082P01AtanH0 q11EdgeS001G007082P01AtanP6 q11EdgeS001G007082P01AtanSeries
    q11EdgeS001G007082P01AtanDown_exact q11EdgeS001G007082P01AtanUp_exact q11EdgeS001G007082P01AtanH0_exact q11EdgeS001G007082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01AtanDown = N3.frac (22596168001) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082P01AtanUp = N3.frac (45192336003) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082P01AtanH0 = N3.frac (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9b95c6ba7b5a302c
  have hBridge7 : q11EdgeS001G007082P01AtanP6 = N3.frac (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_667ba69e475a0781
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22596168001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22596168001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (22596168001 : Int) * (793897578594176459724835392150426252385636454008541361622919118639138070242713656636374655403715481930140465709517945327 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (17939043061501112684181790753101748262666668354086910496188774416804814329039296631492550281080837509298133708700647157333224881327 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanH0) = N3.frac (17939043061501112684181790753101748262666668354086910496188774416804814329039296631492550281080837509298133708700647157333224881327) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22596168001 : Int) * (17718115985701619337274748417678015619798307632166313625011423034300133076484758988300876821861332688372427058266069938016001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) = N3.frac (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) / (13 : Rat)) = N3.frac (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((17939043061501112684181790753101748262666668354086910496188774416804814329039296631492550281080837509298133708700647157333224881327 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanH0) - ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) / (13 : Rat))) = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((17939043061501112684181790753101748262666668354086910496188774416804814329039296631492550281080837509298133708700647157333224881327 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (400361525474117504402810496740861359269264700991910534243613430427126992452906596615641406202385622952216341064698332077425215222184001 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (70482660092738917698509290377371633434082434909639175207427832077213715437734179682368605294548590369592048844676572361883343656201401610546623499993380859 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanH0) + ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) / (13 : Rat))) = N3.frac (70482660092738917698509290377371633434082434909639175207427832077213715437734179682368605294548590369592048844676572361883343656201401610546623499993380859) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45192336003 : Int) * 549755813888 - (22596168001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G007082P01AtanUp - q11EdgeS001G007082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((70482660092738917698509290377371633434082434909639175207427832077213715437734179682368605294548590369592048844676572361883343656201401610546623499993380859 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanH0) + ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P01AtanUp - q11EdgeS001G007082P01AtanDown)) = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P01AtanSeries.lo = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81d2b475d51eebbf
  have hBridge52 : q11EdgeS001G007082P01AtanSeries.hi = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f90184d0217efec6
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanH0) - ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) / (13 : Rat))) = q11EdgeS001G007082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanH0) + ((q11EdgeS001G007082P01AtanDown * q11EdgeS001G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P01AtanUp - q11EdgeS001G007082P01AtanDown)) = q11EdgeS001G007082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_257ed68596e4d31b : q11EdgeS001G007082P01AtanShifted.lo = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76da4b086d1dc2ad : q11EdgeS001G007082P01AtanShifted.hi = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanShifted_exact : atanS q11EdgeS001G007082P01AtanReduced = q11EdgeS001G007082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P01AtanReduced q11EdgeS001G007082P01AtanRatio q11EdgeS001G007082P01AtanIndex q11EdgeS001G007082P01AtanSeries q11EdgeS001G007082P01AtanShifted
    q11EdgeS001G007082P01AtanIndex_exact q11EdgeS001G007082P01AtanRatio_exact q11EdgeS001G007082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01AtanSeries.lo = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81d2b475d51eebbf
  have hBridge5 : q11EdgeS001G007082P01AtanSeries.hi = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f90184d0217efec6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P01AtanSeries.lo) = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P01AtanSeries.hi) = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P01AtanShifted.lo = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_257ed68596e4d31b
  have hBridge17 : q11EdgeS001G007082P01AtanShifted.hi = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76da4b086d1dc2ad
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P01AtanSeries.lo) = q11EdgeS001G007082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P01AtanSeries.hi) = q11EdgeS001G007082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f7dbf65a0ba72cd : q11EdgeS001G007082P01AtanPositive.lo = N3.frac (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_735cc1458af04c56 : q11EdgeS001G007082P01AtanPositive.hi = N3.frac (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P01AtanPositive_exact : atanP q11EdgeS001G007082P01AtanMagnitude = q11EdgeS001G007082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P01AtanMagnitude q11EdgeS001G007082P01AtanReduced q11EdgeS001G007082P01AtanShifted q11EdgeS001G007082P01AtanPositive
    q11EdgeS001G007082P01AtanReduced_exact q11EdgeS001G007082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01AtanMagnitude = N3.frac (5076755719980780998567) (208665778975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt7 : (1 : Int) * 208665778975000000000 < (5076755719980780998567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4868089941005780998566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P01AtanShifted.lo = N3.frac (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_257ed68596e4d31b
  have hBridge24 : q11EdgeS001G007082P01AtanShifted.hi = N3.frac (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76da4b086d1dc2ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (70482660094299410900846202997916999725098428076392167076838605620032105055613317532767401707438318579070198212584225106383119061567229181397048979525761019 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P01AtanShifted.hi) = N3.frac (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (70482660092738917446281529328677605660311821962896518867791070452310078864257718513278600049217434501737962937173629901987048785441452401768737910017460229 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P01AtanShifted.lo) = N3.frac (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P01AtanPositive.lo = N3.frac (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f7dbf65a0ba72cd
  have hBridge46 : q11EdgeS001G007082P01AtanPositive.hi = N3.frac (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_735cc1458af04c56
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P01AtanShifted.hi) = q11EdgeS001G007082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P01AtanShifted.lo) = q11EdgeS001G007082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P01AtanValue_exact : atanI q11EdgeS001G007082P01AtanArgument = q11EdgeS001G007082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P01AtanArgument q11EdgeS001G007082P01AtanMagnitude q11EdgeS001G007082P01AtanPositive q11EdgeS001G007082P01AtanValue
    q11EdgeS001G007082P01AtanMagnitude_exact q11EdgeS001G007082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01AtanArgument = N3.frac (5076755719980780998567) (208665778975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt7 : (0 : Int) * 208665778975000000000 ≤ (5076755719980780998567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076755719980780998567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P01AtanPositive.lo = N3.frac (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f7dbf65a0ba72cd
  have hBridge10 : q11EdgeS001G007082P01AtanPositive.hi = N3.frac (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_735cc1458af04c56
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1681941913571 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15658152671527696575983281678951881027390342095789561485944287135131246212031089983619732906389500450439433741443830494256272138411734108818455367107591431109205752283136 rfl
  have hInt13 : (50061396081043837374697757392693646219242427640381816788155185901157373604765235939855704210929930089661293301909750998540148450870891156848084344617399315044508322381361 : Int) * 1099511627776 < ((1681941913571 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17067761731144913184036278400415839989033361953395864082742427104013450800364276965225460033245698581623263942888099414881288080229380843704445805935608568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P01AtanPositive.lo) = N3.frac (1681941913571) 1099511627776 := root129_rdn_cert (1681941913571 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1681941913573 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15658158141039849040594078427383421994588047813806060983999147777934419487160232536672744626236863203810942574853158031243892496718230378206848178605131564562749170122751 rfl
  have hInt17 : (50061396081073601425432154818810849029104892042980034181404257225353076927969913694009817009846522785865866161356816825327279075601712503392908327914056061491387964965327 : Int) * 1099511627776 ≤ (1681941913573 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17067756261632760719425481651984299021835656235379364584687566461210277525235134412172448313398335828251755109478771877893667721922884574316052994438068435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G007082P01AtanPositive.hi) = N3.frac (1681941913573) 1099511627776 := root129_rup_cert (1681941913573 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P01AtanValue.lo = N3.frac (1681941913571) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G007082P01AtanValue.hi = N3.frac (1681941913573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681941913571 : Int) * 1099511627776 = (1681941913571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P01AtanPositive.lo) = q11EdgeS001G007082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681941913573 : Int) * 1099511627776 = (1681941913573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P01AtanPositive.hi) = q11EdgeS001G007082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P01 : EV := ⟨⟨((-511135031311 : Rat) / 1099511627776), ((-127783757827 : Rat) / 274877906944)⟩, ⟨((778342173183 : Rat) / 1099511627776), ((1520199557 : Rat) / 2147483648)⟩, ⟨((1681941913571 : Rat) / 1099511627776), ((1681941913573 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G007082P01AtU_exact : edge q11EdgeS001G007082P01U q11EdgeS001G007082Y = q11EdgeS001G007082P01 := by
  refine q11Edge082_exact q11EdgeS001G007082P01U q11EdgeS001G007082Y q11EdgeS001G007082P01LogArgument q11EdgeS001G007082P01AtanArgument q11EdgeS001G007082P01LogValue q11EdgeS001G007082P01AtanValue q11EdgeS001G007082P01
    q11EdgeS001G007082P01LogArgument_exact q11EdgeS001G007082P01AtanArgument_exact q11EdgeS001G007082P01LogValue_exact q11EdgeS001G007082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P01U = N3.frac (5076755719980780998567) (2503321172923113102500) := rfl
  have hBridge5 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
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
  have hInt17 : 0 < (2503321172923113102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503321172923113102499 rfl
  have hInt18 : (0 : Int) * 2503321172923113102500 ≤ (5076755719980780998567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076755719980780998567 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P01LogValue.lo = N3.frac (778342173183) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G007082P01LogValue.hi = N3.frac (1520199557) (1073741824) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778342173183 : Int) * (1099511627776 : Int) = (778342173183 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) = N3.frac (778342173183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1520199557 : Int) * (2147483648 : Int) = (1520199557 : Int) * 2 * 1073741824 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) = N3.frac (1520199557) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P01AtanValue.lo = N3.frac (1681941913571) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G007082P01AtanValue.hi = N3.frac (1681941913573) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778342173183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321169454593 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) - (1 : Rat)) = N3.frac (-321169454593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076755719980780998567 : Int) * (-321169454593 : Int) * (2752430737686817663423128535040000 : Int) = (-1630498865688120465751941304568231 : Int) * 2503321172923113102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1630498865688120465751941304568231) (2752430737686817663423128535040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (1681941913571 : Int) * (8601346055271305198197276672 : Int) = (1096761623706233871780390625 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.lo) = N3.frac (1096761623706233871780390625) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1630498865688120465751941304568231 : Int) * 8601346055271305198197276672 + (1096761623706233871780390625 : Int) * 2752430737686817663423128535040000) * (2752430737686817663423128535040000 : Int) = (-1279535146102125626782216304568231 : Int) * 2752430737686817663423128535040000 * 8601346055271305198197276672 := rfl
  have hBridge57 : ((q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.lo)) = N3.frac (-1279535146102125626782216304568231) (2752430737686817663423128535040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1520199557 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-627284091 : Int) * 2147483648 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) - (1 : Rat)) = N3.frac (-627284091) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5375841284544565748873297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076755719980780998567 : Int) * (-627284091 : Int) * (5375841284544565748873297920000 : Int) = (-3184568097037194746156172897597 : Int) * 2503321172923113102500 * 2147483648 := rfl
  have hBridge67 : (q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3184568097037194746156172897597) (5375841284544565748873297920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (1681941913573 : Int) * (8601346055271305198197276672 : Int) = (1096761623707538032898984375 : Int) * 1001328469169245241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.hi) = N3.frac (1096761623707538032898984375) (8601346055271305198197276672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5375841284544565748873297920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8601346055271305198197276672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2687920642272282874436648960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3184568097037194746156172897597 : Int) * 8601346055271305198197276672 + (1096761623707538032898984375 : Int) * 5375841284544565748873297920000) * (2687920642272282874436648960000 : Int) = (-1249546041109991737797153831611 : Int) * 5375841284544565748873297920000 * 8601346055271305198197276672 := rfl
  have hBridge77 : ((q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.hi)) = N3.frac (-1249546041109991737797153831611) (2687920642272282874436648960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752430737686817663423128535040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-511135031311 : Int) * 2752430737686817663423128535040000 ≤ (-1279535146102125626782216304568231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1560244668769753114504908970655744 rfl
  have hInt80 : (-1279535146102125626782216304568231 : Int) * 1099511627776 < ((-511135031311 : Int)+1) * 2752430737686817663423128535040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192186068917064548918219564384255 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.lo))) = N3.frac (-511135031311) 1099511627776 := root129_rdn_cert (-511135031311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2687920642272282874436648960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-511135031308 : Int)-1) * 2687920642272282874436648960000 < (-1249546041109991737797153831611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2047066444821488012156274212863 rfl
  have hInt84 : (-1249546041109991737797153831611 : Int) * 1099511627776 ≤ (-511135031308 : Int) * 2687920642272282874436648960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 640854197450794862280374747136 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.hi))) = N3.frac (-511135031308) 1099511627776 := root129_rup_cert (-511135031308 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P01.g.lo = N3.frac (-511135031311) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-511135031311 : Int) * 1099511627776 = (-511135031311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.lo))) = q11EdgeS001G007082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P01.g.hi = N3.frac (-127783757827) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-511135031308 : Int) * 274877906944 = (-127783757827 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P01AtanValue.hi))) = q11EdgeS001G007082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P01.l.lo = N3.frac (778342173183) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778342173183 : Int) * 1099511627776 = (778342173183 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.lo) = q11EdgeS001G007082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P01.l.hi = N3.frac (1520199557) (2147483648) := rfl
  have hInt102 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1520199557 : Int) * 2147483648 = (1520199557 : Int) * 2147483648 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P01LogValue.hi) = q11EdgeS001G007082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P01.a.lo = N3.frac (1681941913571) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681941913571 : Int) * 1099511627776 = (1681941913571 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G007082P01AtanValue.lo = q11EdgeS001G007082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P01.a.hi = N3.frac (1681941913573) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681941913573 : Int) * 1099511627776 = (1681941913573 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G007082P01AtanValue.hi = q11EdgeS001G007082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P01_exact : edge (q11EdgeS001G007082X - pinnedEdge 1) q11EdgeS001G007082Y = q11EdgeS001G007082P01 := by
  rw [q11EdgeS001G007082P01U_exact]
  exact q11EdgeS001G007082P01AtU_exact

end Li2Lean.P0.Q11Data
end
