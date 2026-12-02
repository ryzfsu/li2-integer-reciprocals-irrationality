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
def q11EdgeS001G007082P05U : Rat := ((3825095133519224447317 : Rat) / 2503321172923113102500)
def q11EdgeS001G007082P05LogArgument : Rat := ((14674894187787697054053962243013644108498489 : Rat) / 6266616894805150732129850060007175506250000)
def q11EdgeS001G007082P05AtanArgument : Rat := ((3825095133519224447317 : Rat) / 208665778975000000000)
theorem q11EdgeS001G007082P05U_exact : q11EdgeS001G007082X - pinnedEdge 5 = q11EdgeS001G007082P05U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (28 : Int) * 5006642345846226205000) * (2503321172923113102500 : Int) = (3825095133519224447317 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 5) = N3.frac (3825095133519224447317) (2503321172923113102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P05U = N3.frac (3825095133519224447317) (2503321172923113102500) := rfl
  have hInt9 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3825095133519224447317 : Int) * 2503321172923113102500 = (3825095133519224447317 : Int) * 2503321172923113102500 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 5) = q11EdgeS001G007082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P05LogArgument_exact : q11EdgeS001G007082P05U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P05LogArgument := by
  have hBridge1 : q11EdgeS001G007082P05U = N3.frac (3825095133519224447317) (2503321172923113102500) := rfl
  have hInt2 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3825095133519224447317 : Int) * (3825095133519224447317 : Int) * (6266616894805150732129850060007175506250000 : Int) = (14631352780472453502003337243013644108498489 : Int) * 2503321172923113102500 * 2503321172923113102500 := rfl
  have hBridge6 : (q11EdgeS001G007082P05U * q11EdgeS001G007082P05U) = N3.frac (14631352780472453502003337243013644108498489) (6266616894805150732129850060007175506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05U ^ 2) = (q11EdgeS001G007082P05U * q11EdgeS001G007082P05U) := pow_two q11EdgeS001G007082P05U
  have hBridge8 : (q11EdgeS001G007082P05U ^ 2) = N3.frac (14631352780472453502003337243013644108498489) (6266616894805150732129850060007175506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14631352780472453502003337243013644108498489 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 6266616894805150732129850060007175506250000) * (6266616894805150732129850060007175506250000 : Int) = (14674894187787697054053962243013644108498489 : Int) * 6266616894805150732129850060007175506250000 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P05U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (14674894187787697054053962243013644108498489) (6266616894805150732129850060007175506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P05LogArgument = N3.frac (14674894187787697054053962243013644108498489) (6266616894805150732129850060007175506250000) := rfl
  have hInt23 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14674894187787697054053962243013644108498489 : Int) * 6266616894805150732129850060007175506250000 = (14674894187787697054053962243013644108498489 : Int) * 6266616894805150732129850060007175506250000 := rfl
  have hBridge26 : ((q11EdgeS001G007082P05U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P05AtanArgument_exact : q11EdgeS001G007082P05U / q11EdgeS001G007082Y = q11EdgeS001G007082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P05U = N3.frac (3825095133519224447317) (2503321172923113102500) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3825095133519224447317 : Int) * 1001328469169245241 * (208665778975000000000 : Int) = (3825095133519224447317 : Int) * 2503321172923113102500 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P05U / q11EdgeS001G007082Y) = N3.frac (3825095133519224447317) (208665778975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P05AtanArgument = N3.frac (3825095133519224447317) (208665778975000000000) := rfl
  have hInt10 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3825095133519224447317 : Int) * 208665778975000000000 = (3825095133519224447317 : Int) * 208665778975000000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P05U / q11EdgeS001G007082Y) = q11EdgeS001G007082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P05LogK : Int := 1
def q11EdgeS001G007082P05LogDown : Rat := ((1287394543715 : Rat) / 1099511627776)
def q11EdgeS001G007082P05LogUp : Rat := ((321848635929 : Rat) / 274877906944)
def q11EdgeS001G007082P05LogY : Rat := ((187882915939 : Rat) / 2386906171491)
theorem q11EdgeS001G007082P05LogK_exact : logRed q11EdgeS001G007082P05LogArgument = q11EdgeS001G007082P05LogK := by
  have hBridge1 : q11EdgeS001G007082P05LogArgument = N3.frac (14674894187787697054053962243013644108498489) (6266616894805150732129850060007175506250000) := rfl
  have hInt2 : (6266616894805150732129850060007175506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1066237911067893061784567715326086899012409 : Int) * 14674894187787697054053962243013644108498489 + (-2496870127309040268443253723139285983004075 : Int) * 6266616894805150732129850060007175506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P05LogArgument.num = (14674894187787697054053962243013644108498489 : Int) ∧ q11EdgeS001G007082P05LogArgument.den = (6266616894805150732129850060007175506250000 : Nat) := N3.canonical hInt2 (1066237911067893061784567715326086899012409) (-2496870127309040268443253723139285983004075) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14674894187787697054053962243013644108498489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14674894187787697054053962243013644108498489 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14674894187787697054053962243013644108498489 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6266616894805150732129850060007175506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6266616894805150732129850060007175506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6266616894805150732129850060007175506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12533233789610301464259700120014351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14674894187787697054053962243013644108498489 : Int) * 1 * (12533233789610301464259700120014351012500000 : Int) = (14674894187787697054053962243013644108498489 : Int) * 6266616894805150732129850060007175506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P05LogArgument / pow2z (1 : Int)) = N3.frac (14674894187787697054053962243013644108498489) (12533233789610301464259700120014351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12533233789610301464259700120014351012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12533233789610301464259700120014351012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14674894187787697054053962243013644108498489 : Int) * 3 ≤ (4 : Int) * 12533233789610301464259700120014351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6108252595078114694876913751016471724504533 rfl
  have hBridge42 : (q11EdgeS001G007082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12533233789610301464259700120014351012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12533233789610301464259700120014351012499999 rfl
  have hInt45 : (2 : Int) * 12533233789610301464259700120014351012500000 ≤ (14674894187787697054053962243013644108498489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18958214984142488233642486489012230300495467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G007082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14674894187787697054053962243013644108498489 : Int) - (Nat.log2 6266616894805150732129850060007175506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G007082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G007082P05LogDown_exact : rdn (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK) = q11EdgeS001G007082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogArgument = N3.frac (14674894187787697054053962243013644108498489) (6266616894805150732129850060007175506250000) := rfl
  have hInt10 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12533233789610301464259700120014351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14674894187787697054053962243013644108498489 : Int) * 1 * (12533233789610301464259700120014351012500000 : Int) = (14674894187787697054053962243013644108498489 : Int) * 6266616894805150732129850060007175506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK) = N3.frac (14674894187787697054053962243013644108498489) (12533233789610301464259700120014351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12533233789610301464259700120014351012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287394543715 : Int) * 12533233789610301464259700120014351012500000 ≤ (14674894187787697054053962243013644108498489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6237846965018869289769756523440234188930464 rfl
  have hInt18 : (14674894187787697054053962243013644108498489 : Int) * 1099511627776 < ((1287394543715 : Int)+1) * 12533233789610301464259700120014351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295386824591432174489943596574116823569535 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK)) = N3.frac (1287394543715) 1099511627776 := root129_rdn_cert (1287394543715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P05LogDown = N3.frac (1287394543715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287394543715 : Int) * 1099511627776 = (1287394543715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK)) = q11EdgeS001G007082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P05LogUp_exact : rup (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK) = q11EdgeS001G007082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogArgument = N3.frac (14674894187787697054053962243013644108498489) (6266616894805150732129850060007175506250000) := rfl
  have hInt10 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12533233789610301464259700120014351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14674894187787697054053962243013644108498489 : Int) * 1 * (12533233789610301464259700120014351012500000 : Int) = (14674894187787697054053962243013644108498489 : Int) * 6266616894805150732129850060007175506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK) = N3.frac (14674894187787697054053962243013644108498489) (12533233789610301464259700120014351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12533233789610301464259700120014351012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287394543716 : Int)-1) * 12533233789610301464259700120014351012500000 < (14674894187787697054053962243013644108498489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6237846965018869289769756523440234188930463 rfl
  have hInt18 : (14674894187787697054053962243013644108498489 : Int) * 1099511627776 ≤ (1287394543716 : Int) * 12533233789610301464259700120014351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6295386824591432174489943596574116823569536 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK)) = N3.frac (1287394543716) 1099511627776 := root129_rup_cert (1287394543716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P05LogUp = N3.frac (321848635929) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287394543716 : Int) * 274877906944 = (321848635929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P05LogArgument / pow2z q11EdgeS001G007082P05LogK)) = q11EdgeS001G007082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P05LogY_exact : logCoordinate q11EdgeS001G007082P05LogDown = q11EdgeS001G007082P05LogY := by
  have hBridge1 : q11EdgeS001G007082P05LogDown = N3.frac (1287394543715) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287394543715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187882915939 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P05LogDown - (1 : Rat)) = N3.frac (187882915939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287394543715 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386906171491 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P05LogDown + (1 : Rat)) = N3.frac (2386906171491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187882915939 : Int) * 1099511627776 * (2386906171491 : Int) = (187882915939 : Int) * 1099511627776 * (2386906171491 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P05LogDown - (1 : Rat)) / (q11EdgeS001G007082P05LogDown + (1 : Rat))) = N3.frac (187882915939) (2386906171491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P05LogDown = ((q11EdgeS001G007082P05LogDown - (1 : Rat)) / (q11EdgeS001G007082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P05LogDown = N3.frac (187882915939) (2386906171491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt23 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187882915939 : Int) * 2386906171491 = (187882915939 : Int) * 2386906171491 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P05LogDown = q11EdgeS001G007082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P05LogH0 : Rat := ((9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404 : Rat) / 9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195)
def q11EdgeS001G007082P05LogH1 : Rat := ((558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329 : Rat) / 1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595)
def q11EdgeS001G007082P05LogH2 : Rat := ((58860452073130228769449978383190428387380364456242940780887921052457501984 : Rat) / 292999271206786820194587571180192979153472576089291205264271352813833996995)
def q11EdgeS001G007082P05LogH3 : Rat := ((4429426144683414522592625108993282838418614594231 : Rat) / 30856530730456277663144721937723128453107552108237)
def q11EdgeS001G007082P05LogH4 : Rat := ((777632490091799088580980 : Rat) / 6963392420724450456977099)
def q11EdgeS001G007082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P05LogP1 : Rat := ((35299990101741340251721 : Rat) / 5697321071501823101163081)
def q11EdgeS001G007082P05LogP2 : Rat := ((1246089301183036597295997881796463755643461841 : Rat) / 32459467391778681697593798402020433827294957412561)
def q11EdgeS001G007082P05LogP3 : Rat := ((43986939997646975629875325928466709048656359116967612976534798078361 : Rat) / 184932007540907005992947479991654269959204768804409773712254386321458860441)
def q11EdgeS001G007082P05LogP4 : Rat := ((1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281 : Rat) / 1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721)
def q11EdgeS001G007082P05LogP5 : Rat := ((54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601 : Rat) / 6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401)
def q11EdgeS001G007082P05LogP6 : Rat := ((1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321 : Rat) / 34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481)
theorem q11EdgeS001G007082P05LogH6_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 6 0 = q11EdgeS001G007082P05LogH6 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P05LogH5_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 5 1 = q11EdgeS001G007082P05LogH5 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35299990101741340251721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5697321071501823101163081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH6)) = q11EdgeS001G007082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 5 0 q11EdgeS001G007082P05LogH6 q11EdgeS001G007082P05LogH5 q11EdgeS001G007082P05LogH6_exact hBridge32
theorem q11EdgeS001G007082P05LogH4_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 4 2 = q11EdgeS001G007082P05LogH4 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH4 = N3.frac (777632490091799088580980) (6963392420724450456977099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62670531786520054112793891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35299990101741340251721 : Int) * (1 : Int) * (62670531786520054112793891 : Int) = (35299990101741340251721 : Int) * 5697321071501823101163081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH5) = N3.frac (35299990101741340251721) (62670531786520054112793891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62670531786520054112793891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6963392420724450456977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62670531786520054112793891 + (35299990101741340251721 : Int) * 9) * (6963392420724450456977099 : Int) = (777632490091799088580980 : Int) * 9 * 62670531786520054112793891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH5)) = N3.frac (777632490091799088580980) (6963392420724450456977099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6963392420724450456977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6963392420724450456977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777632490091799088580980 : Int) * 6963392420724450456977099 = (777632490091799088580980 : Int) * 6963392420724450456977099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH5)) = q11EdgeS001G007082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 4 1 q11EdgeS001G007082P05LogH5 q11EdgeS001G007082P05LogH4 q11EdgeS001G007082P05LogH5_exact hBridge32
theorem q11EdgeS001G007082P05LogH3_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 3 3 = q11EdgeS001G007082P05LogH3 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH3 = N3.frac (4429426144683414522592625108993282838418614594231) (30856530730456277663144721937723128453107552108237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P05LogH4 = N3.frac (777632490091799088580980) (6963392420724450456977099) := rfl
  have hInt19 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6963392420724450456977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4408075818636611094734960276817589779015364586891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35299990101741340251721 : Int) * (777632490091799088580980 : Int) * (4408075818636611094734960276817589779015364586891 : Int) = (3050046578114775408237833167956151343321429620 : Int) * 5697321071501823101163081 * 6963392420724450456977099 := rfl
  have hBridge23 : ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH4) = N3.frac (3050046578114775408237833167956151343321429620) (4408075818636611094734960276817589779015364586891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4408075818636611094734960276817589779015364586891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30856530730456277663144721937723128453107552108237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4408075818636611094734960276817589779015364586891 + (3050046578114775408237833167956151343321429620 : Int) * 7) * (30856530730456277663144721937723128453107552108237 : Int) = (4429426144683414522592625108993282838418614594231 : Int) * 7 * 4408075818636611094734960276817589779015364586891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH4)) = N3.frac (4429426144683414522592625108993282838418614594231) (30856530730456277663144721937723128453107552108237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30856530730456277663144721937723128453107552108237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30856530730456277663144721937723128453107552108237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4429426144683414522592625108993282838418614594231 : Int) * 30856530730456277663144721937723128453107552108237 = (4429426144683414522592625108993282838418614594231 : Int) * 30856530730456277663144721937723128453107552108237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH4)) = q11EdgeS001G007082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 3 2 q11EdgeS001G007082P05LogH4 q11EdgeS001G007082P05LogH3 q11EdgeS001G007082P05LogH4_exact hBridge32
theorem q11EdgeS001G007082P05LogH2_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 2 4 = q11EdgeS001G007082P05LogH2 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH2 = N3.frac (58860452073130228769449978383190428387380364456242940780887921052457501984) (292999271206786820194587571180192979153472576089291205264271352813833996995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P05LogH3 = N3.frac (4429426144683414522592625108993282838418614594231) (30856530730456277663144721937723128453107552108237) := rfl
  have hInt19 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30856530730456277663144721937723128453107552108237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58599854241357364038917514236038595830694515217858241052854270562766799399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35299990101741340251721 : Int) * (4429426144683414522592625108993282838418614594231 : Int) * (58599854241357364038917514236038595830694515217858241052854270562766799399 : Int) = (52119566354572946106492829430366511337169847676939945606730097938140517 : Int) * 5697321071501823101163081 * 30856530730456277663144721937723128453107552108237 := rfl
  have hBridge23 : ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH3) = N3.frac (52119566354572946106492829430366511337169847676939945606730097938140517) (58599854241357364038917514236038595830694515217858241052854270562766799399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58599854241357364038917514236038595830694515217858241052854270562766799399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292999271206786820194587571180192979153472576089291205264271352813833996995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58599854241357364038917514236038595830694515217858241052854270562766799399 + (52119566354572946106492829430366511337169847676939945606730097938140517 : Int) * 5) * (292999271206786820194587571180192979153472576089291205264271352813833996995 : Int) = (58860452073130228769449978383190428387380364456242940780887921052457501984 : Int) * 5 * 58599854241357364038917514236038595830694515217858241052854270562766799399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH3)) = N3.frac (58860452073130228769449978383190428387380364456242940780887921052457501984) (292999271206786820194587571180192979153472576089291205264271352813833996995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292999271206786820194587571180192979153472576089291205264271352813833996995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292999271206786820194587571180192979153472576089291205264271352813833996995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58860452073130228769449978383190428387380364456242940780887921052457501984 : Int) * 292999271206786820194587571180192979153472576089291205264271352813833996995 = (58860452073130228769449978383190428387380364456242940780887921052457501984 : Int) * 292999271206786820194587571180192979153472576089291205264271352813833996995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH3)) = q11EdgeS001G007082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 2 3 q11EdgeS001G007082P05LogH3 q11EdgeS001G007082P05LogH2 q11EdgeS001G007082P05LogH3_exact hBridge32
theorem q11EdgeS001G007082P05LogH1_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 1 5 = q11EdgeS001G007082P05LogH1 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH1 = N3.frac (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329) (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P05LogH2 = N3.frac (58860452073130228769449978383190428387380364456242940780887921052457501984) (292999271206786820194587571180192979153472576089291205264271352813833996995) := rfl
  have hInt19 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292999271206786820194587571180192979153472576089291205264271352813833996995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35299990101741340251721 : Int) * (58860452073130228769449978383190428387380364456242940780887921052457501984 : Int) * (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) = (2077773375565517626001755868237644469921788659402926440702236686150652069457305080150473416914464 : Int) * 5697321071501823101163081 * 292999271206786820194587571180192979153472576089291205264271352813833996995 := rfl
  have hBridge23 : ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH2) = N3.frac (2077773375565517626001755868237644469921788659402926440702236686150652069457305080150473416914464) (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 + (2077773375565517626001755868237644469921788659402926440702236686150652069457305080150473416914464 : Int) * 3) * (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) = (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329 : Int) * 3 * 1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH2)) = N3.frac (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329) (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329 : Int) * 1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 = (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329 : Int) * 1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH2)) = q11EdgeS001G007082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 1 4 q11EdgeS001G007082P05LogH2 q11EdgeS001G007082P05LogH1 q11EdgeS001G007082P05LogH2_exact hBridge32
theorem q11EdgeS001G007082P05LogH0_exact : hsum (q11EdgeS001G007082P05LogY ^ 2) 0 6 = q11EdgeS001G007082P05LogH0 := by
  have hBridge1 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt2 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge6 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge8 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P05LogH0 = N3.frac (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404) (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P05LogH1 = N3.frac (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329) (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595) := rfl
  have hInt19 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35299990101741340251721 : Int) * (558514747302600168231076581849330030398988207608413118271380012868448467134780661814979954603228329 : Int) * (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) = (19715565051458351853473138334328509607049323393423906459190388274362146908216325000759435982471429608616897671100098204209 : Int) * 5697321071501823101163081 * 1669310921781103951815224477943277157787199256847030575492033328546893445195970070204488443558941595 := rfl
  have hBridge23 : ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH1) = N3.frac (19715565051458351853473138334328509607049323393423906459190388274362146908216325000759435982471429608616897671100098204209) (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 + (19715565051458351853473138334328509607049323393423906459190388274362146908216325000759435982471429608616897671100098204209 : Int) * 1) * (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) = (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404 : Int) * 1 * 9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH1)) = N3.frac (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404) (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404 : Int) * 9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 = (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404 : Int) * 9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P05LogY ^ 2) * q11EdgeS001G007082P05LogH1)) = q11EdgeS001G007082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 0 5 q11EdgeS001G007082P05LogH1 q11EdgeS001G007082P05LogH0 q11EdgeS001G007082P05LogH1_exact hBridge32
theorem q11EdgeS001G007082P05LogP0_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P05LogP0 := by
  have hBridge1 : q11EdgeS001G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P05LogP1_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P05LogP1 := by
  have hBridge1 : q11EdgeS001G007082P05LogP1 = N3.frac (35299990101741340251721) (5697321071501823101163081) := rfl
  have hBridge2 : q11EdgeS001G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt4 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge8 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge10 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35299990101741340251721 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 1 * 5697321071501823101163081 := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogP0 * (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35299990101741340251721 : Int) * 5697321071501823101163081 = (35299990101741340251721 : Int) * 5697321071501823101163081 := rfl
  have hBridge19 : (q11EdgeS001G007082P05LogP0 * (q11EdgeS001G007082P05LogY ^ 2)) = q11EdgeS001G007082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 0 q11EdgeS001G007082P05LogP0 q11EdgeS001G007082P05LogP1 q11EdgeS001G007082P05LogP0_exact hBridge19
theorem q11EdgeS001G007082P05LogP2_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P05LogP2 := by
  have hBridge1 : q11EdgeS001G007082P05LogP2 = N3.frac (1246089301183036597295997881796463755643461841) (32459467391778681697593798402020433827294957412561) := rfl
  have hBridge2 : q11EdgeS001G007082P05LogP1 = N3.frac (35299990101741340251721) (5697321071501823101163081) := rfl
  have hBridge3 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt4 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge8 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge10 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge9.trans hBridge8
  have hInt11 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32459467391778681697593798402020433827294957412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35299990101741340251721 : Int) * (35299990101741340251721 : Int) * (32459467391778681697593798402020433827294957412561 : Int) = (1246089301183036597295997881796463755643461841 : Int) * 5697321071501823101163081 * 5697321071501823101163081 := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogP1 * (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (1246089301183036597295997881796463755643461841) (32459467391778681697593798402020433827294957412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32459467391778681697593798402020433827294957412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32459467391778681697593798402020433827294957412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1246089301183036597295997881796463755643461841 : Int) * 32459467391778681697593798402020433827294957412561 = (1246089301183036597295997881796463755643461841 : Int) * 32459467391778681697593798402020433827294957412561 := rfl
  have hBridge19 : (q11EdgeS001G007082P05LogP1 * (q11EdgeS001G007082P05LogY ^ 2)) = q11EdgeS001G007082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 1 q11EdgeS001G007082P05LogP1 q11EdgeS001G007082P05LogP2 q11EdgeS001G007082P05LogP1_exact hBridge19
theorem q11EdgeS001G007082P05LogP3_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P05LogP3 := by
  have hBridge1 : q11EdgeS001G007082P05LogP3 = N3.frac (43986939997646975629875325928466709048656359116967612976534798078361) (184932007540907005992947479991654269959204768804409773712254386321458860441) := rfl
  have hBridge2 : q11EdgeS001G007082P05LogP2 = N3.frac (1246089301183036597295997881796463755643461841) (32459467391778681697593798402020433827294957412561) := rfl
  have hBridge3 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt4 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge8 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge10 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge9.trans hBridge8
  have hInt11 : (32459467391778681697593798402020433827294957412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184932007540907005992947479991654269959204768804409773712254386321458860441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1246089301183036597295997881796463755643461841 : Int) * (35299990101741340251721 : Int) * (184932007540907005992947479991654269959204768804409773712254386321458860441 : Int) = (43986939997646975629875325928466709048656359116967612976534798078361 : Int) * 32459467391778681697593798402020433827294957412561 * 5697321071501823101163081 := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogP2 * (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (43986939997646975629875325928466709048656359116967612976534798078361) (184932007540907005992947479991654269959204768804409773712254386321458860441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184932007540907005992947479991654269959204768804409773712254386321458860441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184932007540907005992947479991654269959204768804409773712254386321458860441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43986939997646975629875325928466709048656359116967612976534798078361 : Int) * 184932007540907005992947479991654269959204768804409773712254386321458860441 = (43986939997646975629875325928466709048656359116967612976534798078361 : Int) * 184932007540907005992947479991654269959204768804409773712254386321458860441 := rfl
  have hBridge19 : (q11EdgeS001G007082P05LogP2 * (q11EdgeS001G007082P05LogY ^ 2)) = q11EdgeS001G007082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 2 q11EdgeS001G007082P05LogP2 q11EdgeS001G007082P05LogP3 q11EdgeS001G007082P05LogP2_exact hBridge19
theorem q11EdgeS001G007082P05LogP4_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P05LogP4 := by
  have hBridge1 : q11EdgeS001G007082P05LogP4 = N3.frac (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281) (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721) := rfl
  have hBridge2 : q11EdgeS001G007082P05LogP3 = N3.frac (43986939997646975629875325928466709048656359116967612976534798078361) (184932007540907005992947479991654269959204768804409773712254386321458860441) := rfl
  have hBridge3 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt4 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge8 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge10 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge9.trans hBridge8
  have hInt11 : (184932007540907005992947479991654269959204768804409773712254386321458860441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43986939997646975629875325928466709048656359116967612976534798078361 : Int) * (35299990101741340251721 : Int) * (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 : Int) = (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281 : Int) * 184932007540907005992947479991654269959204768804409773712254386321458860441 * 5697321071501823101163081 := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogP3 * (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281) (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281 : Int) * 1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 = (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281 : Int) * 1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 := rfl
  have hBridge19 : (q11EdgeS001G007082P05LogP3 * (q11EdgeS001G007082P05LogY ^ 2)) = q11EdgeS001G007082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 3 q11EdgeS001G007082P05LogP3 q11EdgeS001G007082P05LogP4 q11EdgeS001G007082P05LogP3_exact hBridge19
theorem q11EdgeS001G007082P05LogP5_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P05LogP5 := by
  have hBridge1 : q11EdgeS001G007082P05LogP5 = N3.frac (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601) (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401) := rfl
  have hBridge2 : q11EdgeS001G007082P05LogP4 = N3.frac (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281) (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721) := rfl
  have hBridge3 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt4 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge8 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge10 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge9.trans hBridge8
  have hInt11 : (1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1552738546522828492197479377200169590177273032305357212913877660934405935578189050823109281 : Int) * (35299990101741340251721 : Int) * (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 : Int) = (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601 : Int) * 1053617023357943533223635189974587920369582907568385532063802854121805473201612278077118679960578721 * 5697321071501823101163081 := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogP4 * (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601) (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601 : Int) * 6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 = (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601 : Int) * 6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 := rfl
  have hBridge19 : (q11EdgeS001G007082P05LogP4 * (q11EdgeS001G007082P05LogY ^ 2)) = q11EdgeS001G007082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 4 q11EdgeS001G007082P05LogP4 q11EdgeS001G007082P05LogP5 q11EdgeS001G007082P05LogP4_exact hBridge19
theorem q11EdgeS001G007082P05LogP6_exact : (q11EdgeS001G007082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P05LogP6 := by
  have hBridge1 : q11EdgeS001G007082P05LogP6 = N3.frac (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321) (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481) := rfl
  have hBridge2 : q11EdgeS001G007082P05LogP5 = N3.frac (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601) (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401) := rfl
  have hBridge3 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hInt4 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge8 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge10 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge9.trans hBridge8
  have hInt11 : (6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54811655322848081330027911095996221874714244907739271823911429277667960993277028389913474701955757277620431322601 : Int) * (35299990101741340251721 : Int) * (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 : Int) = (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321 : Int) * 6002794468470240229162902897670725640131110278584059198673005664591053882097223550594923248266636741551468953973484959399401 * 5697321071501823101163081 := rfl
  have hBridge15 : (q11EdgeS001G007082P05LogP5 * (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321) (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321 : Int) * 34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 = (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321 : Int) * 34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 := rfl
  have hBridge19 : (q11EdgeS001G007082P05LogP5 * (q11EdgeS001G007082P05LogY ^ 2)) = q11EdgeS001G007082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05LogY ^ 2) 5 q11EdgeS001G007082P05LogP5 q11EdgeS001G007082P05LogP6 q11EdgeS001G007082P05LogP5_exact hBridge19
def q11EdgeS001G007082P05LogPositive : QI := ⟨((935576111481 : Rat) / 1099511627776), ((935576111483 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P05LogPositive_exact : logPos q11EdgeS001G007082P05LogArgument q11EdgeS001G007082P05LogK = q11EdgeS001G007082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P05LogArgument q11EdgeS001G007082P05LogK q11EdgeS001G007082P05LogDown q11EdgeS001G007082P05LogUp q11EdgeS001G007082P05LogY q11EdgeS001G007082P05LogH0 q11EdgeS001G007082P05LogP6 q11EdgeS001G007082P05LogPositive
    q11EdgeS001G007082P05LogDown_exact q11EdgeS001G007082P05LogUp_exact q11EdgeS001G007082P05LogY_exact q11EdgeS001G007082P05LogH0_exact q11EdgeS001G007082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05LogDown = N3.frac (1287394543715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P05LogUp = N3.frac (321848635929) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G007082P05LogY = N3.frac (187882915939) (2386906171491) := rfl
  have hBridge7 : q11EdgeS001G007082P05LogH0 = N3.frac (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404) (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195) := rfl
  have hBridge8 : q11EdgeS001G007082P05LogP6 = N3.frac (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321) (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287394543715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287394543714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386906171491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386906171490 rfl
  have hInt15 : (0 : Int) * 2386906171491 ≤ (187882915939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187882915939 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G007082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187882915939 : Int) * (9530315854603073529745315177853790943559631452014258439336174671679941342823570510099711907516031699144894870015921947458404 : Int) * (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) = (1790583532582508210200175067639764638281293729532615430587219836801063343226171679056903522827951926025299621044193794845912493431101356 : Int) * 2386906171491 * 9510600289551615177891842039519462433952582128620834532876984283405579195915354185098952471533560269536277972344821849254195 := rfl
  have hBridge21 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0) = N3.frac (1790583532582508210200175067639764638281293729532615430587219836801063343226171679056903522827951926025299621044193794845912493431101356) (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1790583532582508210200175067639764638281293729532615430587219836801063343226171679056903522827951926025299621044193794845912493431101356 : Int) * (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) = (3581167065165016420400350135279529276562587459065230861174439673602126686452343358113807045655903852050599242088387589691824986862202712 : Int) * 1 * 22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) = N3.frac (3581167065165016420400350135279529276562587459065230861174439673602126686452343358113807045655903852050599242088387589691824986862202712) (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81631826854402975010764603080928510815057432912043180091929913816814923505160842875224584823814418719764454780170245692334628865010159566811472439723722487061171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187882915939 : Int) * (1934850890356595316431113061878219464998674155566751578517869542797416345195048485121254426640817475912917581074361945809290618296446321 : Int) * (81631826854402975010764603080928510815057432912043180091929913816814923505160842875224584823814418719764454780170245692334628865010159566811472439723722487061171 : Int) = (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * 2386906171491 * 34199847413110085729853999773152455822462062377907483932001338483364399626343302398161181571773345827100692505211930122524942424664087408026314714481 := rfl
  have hBridge31 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) = N3.frac (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419) (81631826854402975010764603080928510815057432912043180091929913816814923505160842875224584823814418719764454780170245692334628865010159566811472439723722487061171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386906171491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187882915939 : Int) * (187882915939 : Int) * (5697321071501823101163081 : Int) = (35299990101741340251721 : Int) * 2386906171491 * 2386906171491 := rfl
  have hBridge36 : (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) = N3.frac (35299990101741340251721) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G007082P05LogY ^ 2) = (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogY) := pow_two q11EdgeS001G007082P05LogY
  have hBridge38 : (q11EdgeS001G007082P05LogY ^ 2) = N3.frac (35299990101741340251721) (5697321071501823101163081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5697321071501823101163081 - (35299990101741340251721 : Int) * 1) * (5697321071501823101163081 : Int) = (5662021081400081760911360 : Int) * 1 * 5697321071501823101163081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2)) = N3.frac (5662021081400081760911360) (5697321071501823101163081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81631826854402975010764603080928510815057432912043180091929913816814923505160842875224584823814418719764454780170245692334628865010159566811472439723722487061171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5697321071501823101163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81126044813372962848953728780604431377737131505791947910238378216717650424937811402118893900979319258741602740199619262154737291099022628302815440990413531381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5662021081400081760911360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * 5697321071501823101163081 * (81126044813372962848953728780604431377737131505791947910238378216717650424937811402118893900979319258741602740199619262154737291099022628302815440990413531381760 : Int) = (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * 81631826854402975010764603080928510815057432912043180091929913816814923505160842875224584823814418719764454780170245692334628865010159566811472439723722487061171 * (5662021081400081760911360 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))) = N3.frac (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419) (81126044813372962848953728780604431377737131505791947910238378216717650424937811402118893900979319258741602740199619262154737291099022628302815440990413531381760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81126044813372962848953728780604431377737131505791947910238378216717650424937811402118893900979319258741602740199619262154737291099022628302815440990413531381760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * (40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 : Int) = (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * 1 * 81126044813372962848953728780604431377737131505791947910238378216717650424937811402118893900979319258741602740199619262154737291099022628302815440990413531381760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2)))) = N3.frac (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419) (40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G007082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G007082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G007082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G007082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((321848635929 : Int) * 1099511627776 - (1287394543715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G007082P05LogUp - q11EdgeS001G007082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287394543715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287394543715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287394543715 : Int) = (1 : Int) * 1099511627776 * (1287394543715 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G007082P05LogUp - q11EdgeS001G007082P05LogDown) / q11EdgeS001G007082P05LogDown) = N3.frac (1) (1287394543715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3581167065165016420400350135279529276562587459065230861174439673602126686452343358113807045655903852050599242088387589691824986862202712 : Int) * 40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 - (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * 22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745) * (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 : Int) = (70388919297312229106026131184908172913144838448692341501274111761689998561969383496633945419289741754691089402421990286009304523897708350029282919223584080468559 : Int) * 22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 * 40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) = N3.frac (70388919297312229106026131184908172913144838448692341501274111761689998561969383496633945419289741754691089402421990286009304523897708350029282919223584080468559) (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G007082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (42552303931574945036816168622333943612819120720086642599707706469721515401569172164121047635592103569324380404577055544076066503624403424803303234619834368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70388919297312229106026131184908172913144838448692341501274111761689998561969383496633945419289741754691089402421990286009304523897708350029282919223584080468559 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680) * (42552303931574945036816168622333943612819120720086642599707706469721515401569172164121047635592103569324380404577055544076066503624403424803303234619834368000000000000000000000 : Int) = (36207819945844943021861867174761724741248019696434685122462783041070235987453235677338195286586639543529757684306384978272652353641696615592498517931179784813554641207150252831 : Int) * 446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogK : Rat) * L2.lo)) = N3.frac (36207819945844943021861867174761724741248019696434685122462783041070235987453235677338195286586639543529757684306384978272652353641696615592498517931179784813554641207150252831) (42552303931574945036816168622333943612819120720086642599707706469721515401569172164121047635592103569324380404577055544076066503624403424803303234619834368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3581167065165016420400350135279529276562587459065230861174439673602126686452343358113807045655903852050599242088387589691824986862202712 : Int) * 40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 + (363525427187367503571267920889070413197339449116799795729968441518775338090665901089065937662788351973188851169229562772547422562612559510868810419 : Int) * 22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745) * (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 : Int) = (70388919297320226665424253269986740807404397997782682969154681357196057867682796554071940069113701205319670746165400440735027574278704393325660395532823194297777 : Int) * 22700910525714841833297143587031125199608154259260103490846805925573389161711716283257804804822742504479543292903535096301777321121154745 * 40563022406686481424476864390302215688868565752895973955119189108358825212468905701059446950489659629370801370099809631077368645549511314151407720495206765690880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) = N3.frac (70388919297320226665424253269986740807404397997782682969154681357196057867682796554071940069113701205319670746165400440735027574278704393325660395532823194297777) (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287394543715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (63741892353364470809892215470474910368222031897407959072330154313135296762451137530236273779340893703296973581585415134550150728720660636523640703635324917514240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70388919297320226665424253269986740807404397997782682969154681357196057867682796554071940069113701205319670746165400440735027574278704393325660395532823194297777 : Int) * 1287394543715 + (1 : Int) * 446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680) * (63741892353364470809892215470474910368222031897407959072330154313135296762451137530236273779340893703296973581585415134550150728720660636523640703635324917514240 : Int) = (10055559899666687559268302565173467577702176640123319751099581108907801177297299482743928515664475519933025061725322412064960210632535904681759450538264928947847 : Int) * 446193246473551295669245508293324372577554223281855713506311080191947077337157962711653916455386255923078815071097905941851055101044624455665484925447274422599680 * 1287394543715 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogUp - q11EdgeS001G007082P05LogDown) / q11EdgeS001G007082P05LogDown)) = N3.frac (10055559899666687559268302565173467577702176640123319751099581108907801177297299482743928515664475519933025061725322412064960210632535904681759450538264928947847) (63741892353364470809892215470474910368222031897407959072330154313135296762451137530236273779340893703296973581585415134550150728720660636523640703635324917514240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G007082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (63741892353364470809892215470474910368222031897407959072330154313135296762451137530236273779340893703296973581585415134550150728720660636523640703635324917514240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6078900561653563576688024088904849087545588674298091799958243781388787914509881737731578233656014795617768629225293649153723786232057632114757604945690624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10055559899666687559268302565173467577702176640123319751099581108907801177297299482743928515664475519933025061725322412064960210632535904681759450538264928947847 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 63741892353364470809892215470474910368222031897407959072330154313135296762451137530236273779340893703296973581585415134550150728720660636523640703635324917514240) * (6078900561653563576688024088904849087545588674298091799958243781388787914509881737731578233656014795617768629225293649153723786232057632114757604945690624000000000000000000000 : Int) = (5172545706554108395579426252694935856536163310358199868865910422797599562241903911301357485580137338740680311501409969386247129567324741807666254711523911435653335019652981207 : Int) * 63741892353364470809892215470474910368222031897407959072330154313135296762451137530236273779340893703296973581585415134550150728720660636523640703635324917514240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogUp - q11EdgeS001G007082P05LogDown) / q11EdgeS001G007082P05LogDown)) + ((q11EdgeS001G007082P05LogK : Rat) * L2.hi)) = N3.frac (5172545706554108395579426252694935856536163310358199868865910422797599562241903911301357485580137338740680311501409969386247129567324741807666254711523911435653335019652981207) (6078900561653563576688024088904849087545588674298091799958243781388787914509881737731578233656014795617768629225293649153723786232057632114757604945690624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (42552303931574945036816168622333943612819120720086642599707706469721515401569172164121047635592103569324380404577055544076066503624403424803303234619834368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935576111481 : Int) * 42552303931574945036816168622333943612819120720086642599707706469721515401569172164121047635592103569324380404577055544076066503624403424803303234619834368000000000000000000000 ≤ (36207819945844943021861867174761724741248019696434685122462783041070235987453235677338195286586639543529757684306384978272652353641696615592498517931179784813554641207150252831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15738095994542507232970419273632958659232289821923637335261187346423573315681723317817510942648946922722476611439277758664698160564760615644951814733689214393420100422762233856 rfl
  have hInt114 : (36207819945844943021861867174761724741248019696434685122462783041070235987453235677338195286586639543529757684306384978272652353641696615592498517931179784813554641207150252831 : Int) * 1099511627776 < ((935576111481 : Int)+1) * 42552303931574945036816168622333943612819120720086642599707706469721515401569172164121047635592103569324380404577055544076066503624403424803303234619834368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26814207937032437803845749348700984953586830898163005264446519123297942085887448846303536692943156646601903793137777785411368343059642809158351419886145153606579899577237766143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogK : Rat) * L2.lo))) = N3.frac (935576111481) 1099511627776 := root129_rdn_cert (935576111481 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6078900561653563576688024088904849087545588674298091799958243781388787914509881737731578233656014795617768629225293649153723786232057632114757604945690624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935576111483 : Int)-1) * 6078900561653563576688024088904849087545588674298091799958243781388787914509881737731578233656014795617768629225293649153723786232057632114757604945690624000000000000000000000 < (5172545706554108395579426252694935856536163310358199868865910422797599562241903911301357485580137338740680311501409969386247129567324741807666254711523911435653335019652981207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1480942757833200461212261152048083079284897508302985084863195775669395341741768125934910147671167132384355564156029115098117500900640011536319373255514701501714317559707205631 rfl
  have hInt118 : (5172545706554108395579426252694935856536163310358199868865910422797599562241903911301357485580137338740680311501409969386247129567324741807666254711523911435653335019652981207 : Int) * 1099511627776 ≤ (935576111483 : Int) * 6078900561653563576688024088904849087545588674298091799958243781388787914509881737731578233656014795617768629225293649153723786232057632114757604945690624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4597957803820363115475762936856766008260691165995106715095048005719392572768113611796668085984847663233413065069264534055606285331417620578438231690175922498285682440292794368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogUp - q11EdgeS001G007082P05LogDown) / q11EdgeS001G007082P05LogDown)) + ((q11EdgeS001G007082P05LogK : Rat) * L2.hi))) = N3.frac (935576111483) 1099511627776 := root129_rup_cert (935576111483 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G007082P05LogPositive.lo = N3.frac (935576111481) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G007082P05LogPositive.hi = N3.frac (935576111483) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935576111481 : Int) * 1099511627776 = (935576111481 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogK : Rat) * L2.lo))) = q11EdgeS001G007082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935576111483 : Int) * 1099511627776 = (935576111483 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G007082P05LogY * q11EdgeS001G007082P05LogP6) / ((1 : Rat) - (q11EdgeS001G007082P05LogY ^ 2))))) + ((q11EdgeS001G007082P05LogUp - q11EdgeS001G007082P05LogDown) / q11EdgeS001G007082P05LogDown)) + ((q11EdgeS001G007082P05LogK : Rat) * L2.hi))) = q11EdgeS001G007082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G007082P05LogValue : QI := ⟨((935576111481 : Rat) / 1099511627776), ((935576111483 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G007082P05LogValue_exact : logI q11EdgeS001G007082P05LogArgument = q11EdgeS001G007082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P05LogArgument q11EdgeS001G007082P05LogK q11EdgeS001G007082P05LogPositive q11EdgeS001G007082P05LogValue q11EdgeS001G007082P05LogK_exact q11EdgeS001G007082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05LogArgument = N3.frac (14674894187787697054053962243013644108498489) (6266616894805150732129850060007175506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6266616894805150732129850060007175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6266616894805150732129850060007175506249999 rfl
  have hInt7 : (0 : Int) * 6266616894805150732129850060007175506250000 < (14674894187787697054053962243013644108498489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14674894187787697054053962243013644108498488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P05LogPositive.lo = N3.frac (935576111481) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082P05LogPositive.hi = N3.frac (935576111483) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G007082P05LogValue.lo = N3.frac (935576111481) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082P05LogValue.hi = N3.frac (935576111483) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935576111481 : Int) * 1099511627776 = (935576111481 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082P05LogPositive.lo = q11EdgeS001G007082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935576111483 : Int) * 1099511627776 = (935576111483 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G007082P05LogPositive.hi = q11EdgeS001G007082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P05AtanMagnitude : Rat := ((3825095133519224447317 : Rat) / 208665778975000000000)
def q11EdgeS001G007082P05AtanReduced : Rat := ((208665778975000000000 : Rat) / 3825095133519224447317)
def q11EdgeS001G007082P05AtanRatio : Rat := ((208665778975000000000 : Rat) / 3825095133519224447317)
def q11EdgeS001G007082P05AtanDown : Rat := ((59980325271 : Rat) / 1099511627776)
def q11EdgeS001G007082P05AtanUp : Rat := ((7497540659 : Rat) / 137438953472)
def q11EdgeS001G007082P05AtanIndex : Nat := 0
theorem q11EdgeS001G007082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P05AtanArgument = q11EdgeS001G007082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P05AtanArgument = N3.frac (3825095133519224447317) (208665778975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt5 : (0 : Int) * 208665778975000000000 ≤ (3825095133519224447317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825095133519224447317 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P05AtanMagnitude = N3.frac (3825095133519224447317) (208665778975000000000) := rfl
  have hInt8 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3825095133519224447317 : Int) * 208665778975000000000 = (3825095133519224447317 : Int) * 208665778975000000000 := rfl
  have hBridge11 : q11EdgeS001G007082P05AtanArgument = q11EdgeS001G007082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P05AtanMagnitude = q11EdgeS001G007082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P05AtanMagnitude = N3.frac (3825095133519224447317) (208665778975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt5 : (1 : Int) * 208665778975000000000 < (3825095133519224447317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3616429354544224447316 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (208665778975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 208665778975000000000 * (3825095133519224447317 : Int) = (208665778975000000000 : Int) * 1 * (3825095133519224447317 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P05AtanMagnitude) = N3.frac (208665778975000000000) (3825095133519224447317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P05AtanReduced = N3.frac (208665778975000000000) (3825095133519224447317) := rfl
  have hInt14 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (208665778975000000000 : Int) * 3825095133519224447317 = (208665778975000000000 : Int) * 3825095133519224447317 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P05AtanMagnitude) = q11EdgeS001G007082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P05AtanIndex_exact : atIdx q11EdgeS001G007082P05AtanReduced = q11EdgeS001G007082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P05AtanReduced = N3.frac (208665778975000000000) (3825095133519224447317) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3825095133519224447317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3825095133519224447316 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (208665778975000000000 : Int) * 8 < (1 : Int) * 3825095133519224447317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2155768901719224447316 rfl
  have hBridge13 : q11EdgeS001G007082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P05AtanIndex]
theorem q11EdgeS001G007082P05AtanRatio_exact : (q11EdgeS001G007082P05AtanReduced - (q11EdgeS001G007082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P05AtanReduced * ((q11EdgeS001G007082P05AtanIndex : Rat) / 4)) = q11EdgeS001G007082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P05AtanReduced = N3.frac (208665778975000000000) (3825095133519224447317) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((208665778975000000000 : Int) * 1 - (0 : Int) * 3825095133519224447317) * (3825095133519224447317 : Int) = (208665778975000000000 : Int) * 3825095133519224447317 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P05AtanReduced - ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (208665778975000000000) (3825095133519224447317) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208665778975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3825095133519224447317 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P05AtanReduced * ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P05AtanReduced * ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (208665778975000000000 : Int) * 1 * (3825095133519224447317 : Int) = (208665778975000000000 : Int) * 3825095133519224447317 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P05AtanReduced - ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P05AtanReduced * ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (208665778975000000000) (3825095133519224447317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P05AtanRatio = N3.frac (208665778975000000000) (3825095133519224447317) := rfl
  have hInt35 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3825095133519224447317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (208665778975000000000 : Int) * 3825095133519224447317 = (208665778975000000000 : Int) * 3825095133519224447317 := rfl
  have hBridge38 : ((q11EdgeS001G007082P05AtanReduced - ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P05AtanReduced * ((q11EdgeS001G007082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P05AtanDown_exact : rdn q11EdgeS001G007082P05AtanRatio = q11EdgeS001G007082P05AtanDown := by
  have hBridge1 : q11EdgeS001G007082P05AtanRatio = N3.frac (208665778975000000000) (3825095133519224447317) := rfl
  have hInt2 : 0 < (3825095133519224447317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59980325271 : Int) * 3825095133519224447317 ≤ (208665778975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947029527871136752093 rfl
  have hInt4 : (208665778975000000000 : Int) * 1099511627776 < ((59980325271 : Int)+1) * 3825095133519224447317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2878065605648087695223 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P05AtanRatio) = N3.frac (59980325271) 1099511627776 := root129_rdn_cert (59980325271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59980325271 : Int) * 1099511627776 = (59980325271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P05AtanRatio) = q11EdgeS001G007082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P05AtanUp_exact : rup q11EdgeS001G007082P05AtanRatio = q11EdgeS001G007082P05AtanUp := by
  have hBridge1 : q11EdgeS001G007082P05AtanRatio = N3.frac (208665778975000000000) (3825095133519224447317) := rfl
  have hInt2 : 0 < (3825095133519224447317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59980325272 : Int)-1) * 3825095133519224447317 < (208665778975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947029527871136752092 rfl
  have hInt4 : (208665778975000000000 : Int) * 1099511627776 ≤ (59980325272 : Int) * 3825095133519224447317 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2878065605648087695224 rfl
  have hBridge5 : (rup q11EdgeS001G007082P05AtanRatio) = N3.frac (59980325272) 1099511627776 := root129_rup_cert (59980325272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P05AtanUp = N3.frac (7497540659) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59980325272 : Int) * 137438953472 = (7497540659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P05AtanRatio) = q11EdgeS001G007082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P05AtanH0 : Rat := ((993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G007082P05AtanH1 : Rat := ((820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G007082P05AtanH2 : Rat := ((135758704133362087854177651761407383144297482816148786244676577314520326477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G007082P05AtanH3 : Rat := ((16039398112020046459532648850153333459953873390055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G007082P05AtanH4 : Rat := ((13265805260984386270756967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G007082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P05AtanP1 : Rat := ((3597639419614961223441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G007082P05AtanP2 : Rat := ((12943009393567475038593794147894051527880481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G007082P05AtanP3 : Rat := ((46564280802745082126820190080554023953739027987512214917383555121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G007082P05AtanP4 : Rat := ((167521492161975897958947058254829308345999434440305156768409558001194836494864220791361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G007082P05AtanP5 : Rat := ((602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G007082P05AtanP6 : Rat := ((2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G007082P05AtanH6_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 6 0 = q11EdgeS001G007082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P05AtanH5_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 5 1 = q11EdgeS001G007082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3597639419614961223441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH6)) = q11EdgeS001G007082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P05AtanDown ^ 2) 5 0 q11EdgeS001G007082P05AtanH6 q11EdgeS001G007082P05AtanH5 q11EdgeS001G007082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e822fcc5fe039cca : q11EdgeS001G007082P05AtanH4 = N3.frac (13265805260984386270756967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanH4_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 4 2 = q11EdgeS001G007082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH4 = N3.frac (13265805260984386270756967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e822fcc5fe039cca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3597639419614961223441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3597639419614961223441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH5) = N3.frac (-3597639419614961223441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3597639419614961223441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265805260984386270756967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH5)) = N3.frac (13265805260984386270756967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265805260984386270756967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265805260984386270756967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH5)) = q11EdgeS001G007082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P05AtanDown ^ 2) 4 1 q11EdgeS001G007082P05AtanH5 q11EdgeS001G007082P05AtanH4 q11EdgeS001G007082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ffc5e8bbd4129e98 : q11EdgeS001G007082P05AtanH3 = N3.frac (16039398112020046459532648850153333459953873390055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanH3_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 3 3 = q11EdgeS001G007082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH3 = N3.frac (16039398112020046459532648850153333459953873390055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffc5e8bbd4129e98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P05AtanH4 = N3.frac (13265805260984386270756967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e822fcc5fe039cca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3597639419614961223441 : Int) * (13265805260984386270756967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5302842659983662958269187103682822323054940383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH4) = N3.frac (-5302842659983662958269187103682822323054940383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5302842659983662958269187103682822323054940383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039398112020046459532648850153333459953873390055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH4)) = N3.frac (16039398112020046459532648850153333459953873390055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039398112020046459532648850153333459953873390055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039398112020046459532648850153333459953873390055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH4)) = q11EdgeS001G007082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P05AtanDown ^ 2) 3 2 q11EdgeS001G007082P05AtanH4 q11EdgeS001G007082P05AtanH3 q11EdgeS001G007082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_edf5f63205e5df09 : q11EdgeS001G007082P05AtanH2 = N3.frac (135758704133362087854177651761407383144297482816148786244676577314520326477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanH2_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 2 4 = q11EdgeS001G007082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH2 = N3.frac (135758704133362087854177651761407383144297482816148786244676577314520326477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edf5f63205e5df09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P05AtanH3 = N3.frac (16039398112020046459532648850153333459953873390055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ffc5e8bbd4129e98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3597639419614961223441 : Int) * (16039398112020046459532648850153333459953873390055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-57703970914701104747251159159468514883755448654774706137420037002279255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH3) = N3.frac (-57703970914701104747251159159468514883755448654774706137420037002279255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-57703970914701104747251159159468514883755448654774706137420037002279255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135758704133362087854177651761407383144297482816148786244676577314520326477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH3)) = N3.frac (135758704133362087854177651761407383144297482816148786244676577314520326477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135758704133362087854177651761407383144297482816148786244676577314520326477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135758704133362087854177651761407383144297482816148786244676577314520326477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH3)) = q11EdgeS001G007082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P05AtanDown ^ 2) 2 3 q11EdgeS001G007082P05AtanH3 q11EdgeS001G007082P05AtanH2 q11EdgeS001G007082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59e33b6bef7908ab : q11EdgeS001G007082P05AtanH1 = N3.frac (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanH1_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 1 5 = q11EdgeS001G007082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH1 = N3.frac (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59e33b6bef7908ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P05AtanH2 = N3.frac (135758704133362087854177651761407383144297482816148786244676577314520326477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edf5f63205e5df09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3597639419614961223441 : Int) * (135758704133362087854177651761407383144297482816148786244676577314520326477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-488410865546028019050947736977145199647716322208279424637928965113632987569098443087358665347357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH2) = N3.frac (-488410865546028019050947736977145199647716322208279424637928965113632987569098443087358665347357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-488410865546028019050947736977145199647716322208279424637928965113632987569098443087358665347357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH2)) = N3.frac (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH2)) = q11EdgeS001G007082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P05AtanDown ^ 2) 1 4 q11EdgeS001G007082P05AtanH2 q11EdgeS001G007082P05AtanH1 q11EdgeS001G007082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_368ce1ee6149b784 : q11EdgeS001G007082P05AtanH0 = N3.frac (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanH0_exact : hsum (-q11EdgeS001G007082P05AtanDown ^ 2) 0 6 = q11EdgeS001G007082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge8 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (-3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P05AtanH0 = N3.frac (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_368ce1ee6149b784
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P05AtanH1 = N3.frac (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59e33b6bef7908ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3597639419614961223441 : Int) * (820889776232912297664930513664346128523098092140686478155697232116213695462839316429578327474539689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-984421806044809996117205380199083267666005603835627998901236094996905423657112102034830928417874774736627387308583883283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH1) = N3.frac (-984421806044809996117205380199083267666005603835627998901236094996905423657112102034830928417874774736627387308583883283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-984421806044809996117205380199083267666005603835627998901236094996905423657112102034830928417874774736627387308583883283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH1)) = N3.frac (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P05AtanDown ^ 2)) * q11EdgeS001G007082P05AtanH1)) = q11EdgeS001G007082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P05AtanDown ^ 2) 0 5 q11EdgeS001G007082P05AtanH1 q11EdgeS001G007082P05AtanH0 q11EdgeS001G007082P05AtanH1_exact hBridge33
theorem q11EdgeS001G007082P05AtanP0_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a355551a95e1a423 : q11EdgeS001G007082P05AtanP1 = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanP1_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP1 = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a355551a95e1a423
  have hBridge2 : q11EdgeS001G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge10 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3597639419614961223441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05AtanP0 * (q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3597639419614961223441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3597639419614961223441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P05AtanP0 * (q11EdgeS001G007082P05AtanDown ^ 2)) = q11EdgeS001G007082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05AtanDown ^ 2) 0 q11EdgeS001G007082P05AtanP0 q11EdgeS001G007082P05AtanP1 q11EdgeS001G007082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b30f2b8da0e3cf9b : q11EdgeS001G007082P05AtanP2 = N3.frac (12943009393567475038593794147894051527880481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanP2_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP2 = N3.frac (12943009393567475038593794147894051527880481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b30f2b8da0e3cf9b
  have hBridge2 : q11EdgeS001G007082P05AtanP1 = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a355551a95e1a423
  have hBridge3 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge10 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3597639419614961223441 : Int) * (3597639419614961223441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12943009393567475038593794147894051527880481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05AtanP1 * (q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (12943009393567475038593794147894051527880481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12943009393567475038593794147894051527880481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12943009393567475038593794147894051527880481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P05AtanP1 * (q11EdgeS001G007082P05AtanDown ^ 2)) = q11EdgeS001G007082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05AtanDown ^ 2) 1 q11EdgeS001G007082P05AtanP1 q11EdgeS001G007082P05AtanP2 q11EdgeS001G007082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b2ce9e1078580b30 : q11EdgeS001G007082P05AtanP3 = N3.frac (46564280802745082126820190080554023953739027987512214917383555121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanP3_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP3 = N3.frac (46564280802745082126820190080554023953739027987512214917383555121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2ce9e1078580b30
  have hBridge2 : q11EdgeS001G007082P05AtanP2 = N3.frac (12943009393567475038593794147894051527880481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b30f2b8da0e3cf9b
  have hBridge3 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge10 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12943009393567475038593794147894051527880481 : Int) * (3597639419614961223441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (46564280802745082126820190080554023953739027987512214917383555121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05AtanP2 * (q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (46564280802745082126820190080554023953739027987512214917383555121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46564280802745082126820190080554023953739027987512214917383555121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (46564280802745082126820190080554023953739027987512214917383555121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P05AtanP2 * (q11EdgeS001G007082P05AtanDown ^ 2)) = q11EdgeS001G007082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05AtanDown ^ 2) 2 q11EdgeS001G007082P05AtanP2 q11EdgeS001G007082P05AtanP3 q11EdgeS001G007082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7c8db1d65de581d : q11EdgeS001G007082P05AtanP4 = N3.frac (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanP4_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP4 = N3.frac (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7c8db1d65de581d
  have hBridge2 : q11EdgeS001G007082P05AtanP3 = N3.frac (46564280802745082126820190080554023953739027987512214917383555121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2ce9e1078580b30
  have hBridge3 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge10 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46564280802745082126820190080554023953739027987512214917383555121 : Int) * (3597639419614961223441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05AtanP3 * (q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P05AtanP3 * (q11EdgeS001G007082P05AtanDown ^ 2)) = q11EdgeS001G007082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05AtanDown ^ 2) 3 q11EdgeS001G007082P05AtanP3 q11EdgeS001G007082P05AtanP4 q11EdgeS001G007082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b6a7ec23756d8fb4 : q11EdgeS001G007082P05AtanP5 = N3.frac (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanP5_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP5 = N3.frac (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6a7ec23756d8fb4
  have hBridge2 : q11EdgeS001G007082P05AtanP4 = N3.frac (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7c8db1d65de581d
  have hBridge3 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge10 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167521492161975897958947058254829308345999434440305156768409558001194836494864220791361 : Int) * (3597639419614961223441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05AtanP4 * (q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P05AtanP4 * (q11EdgeS001G007082P05AtanDown ^ 2)) = q11EdgeS001G007082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05AtanDown ^ 2) 4 q11EdgeS001G007082P05AtanP4 q11EdgeS001G007082P05AtanP5 q11EdgeS001G007082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ddc0c025a191c058 : q11EdgeS001G007082P05AtanP6 = N3.frac (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanP6_exact : (q11EdgeS001G007082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P05AtanP6 = N3.frac (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ddc0c025a191c058
  have hBridge2 : q11EdgeS001G007082P05AtanP5 = N3.frac (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b6a7ec23756d8fb4
  have hBridge3 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59980325271 : Int) * (59980325271 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3597639419614961223441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P05AtanDown ^ 2) = (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanDown) := pow_two q11EdgeS001G007082P05AtanDown
  have hBridge10 : (q11EdgeS001G007082P05AtanDown ^ 2) = N3.frac (3597639419614961223441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602681923834643245197620170860451924558610986101227678720309010089147836561356138962413365590291509763493201 : Int) * (3597639419614961223441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P05AtanP5 * (q11EdgeS001G007082P05AtanDown ^ 2)) = N3.frac (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P05AtanP5 * (q11EdgeS001G007082P05AtanDown ^ 2)) = q11EdgeS001G007082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P05AtanDown ^ 2) 5 q11EdgeS001G007082P05AtanP5 q11EdgeS001G007082P05AtanP6 q11EdgeS001G007082P05AtanP5_exact hBridge19
def q11EdgeS001G007082P05AtanSeries : QI := ⟨((936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Rat) / (5005 * 2 ^ 520)), ((936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G007082P05AtanShifted : QI := ⟨((936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Rat) / (5005 * 2 ^ 520)), ((936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G007082P05AtanPositive : QI := ⟨((496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G007082P05AtanValue : QI := ⟨((833593946665 : Rat) / 549755813888), ((416796973333 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3adf922acb7f9fe0 : q11EdgeS001G007082P05AtanSeries.lo = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acb27dbf18368624 : q11EdgeS001G007082P05AtanSeries.hi = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanSeries_exact : atser q11EdgeS001G007082P05AtanRatio = q11EdgeS001G007082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P05AtanRatio q11EdgeS001G007082P05AtanDown q11EdgeS001G007082P05AtanUp q11EdgeS001G007082P05AtanH0 q11EdgeS001G007082P05AtanP6 q11EdgeS001G007082P05AtanSeries
    q11EdgeS001G007082P05AtanDown_exact q11EdgeS001G007082P05AtanUp_exact q11EdgeS001G007082P05AtanH0_exact q11EdgeS001G007082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05AtanDown = N3.frac (59980325271) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P05AtanUp = N3.frac (7497540659) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G007082P05AtanH0 = N3.frac (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_368ce1ee6149b784
  have hBridge7 : q11EdgeS001G007082P05AtanP6 = N3.frac (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ddc0c025a191c058
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59980325271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59980325271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (59980325271 : Int) * (993181781257414997021411675840960488349270724635415424440902616173152429052826747830378630084435190328086093822199201066477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (59571366293050922901977768468538022556248263919270090044175862234900547952052298776875203767551808910197397114347331720523620554040267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanH0) = N3.frac (59571366293050922901977768468538022556248263919270090044175862234900547952052298776875203767551808910197397114347331720523620554040267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59980325271 : Int) * (2168232246676894189952168559923572040040436032692964267182445590535520671029702223677709965098532670843542585052082994444845324641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) = N3.frac (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) / (13 : Rat)) = N3.frac (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((59571366293050922901977768468538022556248263919270090044175862234900547952052298776875203767551808910197397114347331720523620554040267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanH0) - ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) / (13 : Rat))) = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((59571366293050922901977768468538022556248263919270090044175862234900547952052298776875203767551808910197397114347331720523620554040267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (130051275418751222353381130156035505861826389233592786818783237221580208927705725878461041579008047162016062201364120482889508641250771302711 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (936225716678068498894095930277320261828924579836703515066437488480635839047571573537681168432003906098774365483452481301281944596425161915850415066699120200631 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanH0) + ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) / (13 : Rat))) = N3.frac (936225716678068498894095930277320261828924579836703515066437488480635839047571573537681168432003906098774365483452481301281944596425161915850415066699120200631) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7497540659 : Int) * 1099511627776 - (59980325271 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G007082P05AtanUp - q11EdgeS001G007082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((936225716678068498894095930277320261828924579836703515066437488480635839047571573537681168432003906098774365483452481301281944596425161915850415066699120200631 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanH0) + ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P05AtanUp - q11EdgeS001G007082P05AtanDown)) = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P05AtanSeries.lo = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3adf922acb7f9fe0
  have hBridge52 : q11EdgeS001G007082P05AtanSeries.hi = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acb27dbf18368624
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanH0) - ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) / (13 : Rat))) = q11EdgeS001G007082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanH0) + ((q11EdgeS001G007082P05AtanDown * q11EdgeS001G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P05AtanUp - q11EdgeS001G007082P05AtanDown)) = q11EdgeS001G007082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f89d2e9eb41d5062 : q11EdgeS001G007082P05AtanShifted.lo = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd4fdc54f5cdfd57 : q11EdgeS001G007082P05AtanShifted.hi = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanShifted_exact : atanS q11EdgeS001G007082P05AtanReduced = q11EdgeS001G007082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P05AtanReduced q11EdgeS001G007082P05AtanRatio q11EdgeS001G007082P05AtanIndex q11EdgeS001G007082P05AtanSeries q11EdgeS001G007082P05AtanShifted
    q11EdgeS001G007082P05AtanIndex_exact q11EdgeS001G007082P05AtanRatio_exact q11EdgeS001G007082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05AtanSeries.lo = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3adf922acb7f9fe0
  have hBridge5 : q11EdgeS001G007082P05AtanSeries.hi = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acb27dbf18368624
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P05AtanSeries.lo) = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P05AtanSeries.hi) = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P05AtanShifted.lo = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89d2e9eb41d5062
  have hBridge17 : q11EdgeS001G007082P05AtanShifted.hi = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd4fdc54f5cdfd57
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P05AtanSeries.lo) = q11EdgeS001G007082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P05AtanSeries.hi) = q11EdgeS001G007082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2b4261e8d6d4b817 : q11EdgeS001G007082P05AtanPositive.lo = N3.frac (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27c6a18d68538e16 : q11EdgeS001G007082P05AtanPositive.hi = N3.frac (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P05AtanPositive_exact : atanP q11EdgeS001G007082P05AtanMagnitude = q11EdgeS001G007082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P05AtanMagnitude q11EdgeS001G007082P05AtanReduced q11EdgeS001G007082P05AtanShifted q11EdgeS001G007082P05AtanPositive
    q11EdgeS001G007082P05AtanReduced_exact q11EdgeS001G007082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05AtanMagnitude = N3.frac (3825095133519224447317) (208665778975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt7 : (1 : Int) * 208665778975000000000 < (3825095133519224447317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3616429354544224447316 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P05AtanShifted.lo = N3.frac (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f89d2e9eb41d5062
  have hBridge24 : q11EdgeS001G007082P05AtanShifted.hi = N3.frac (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd4fdc54f5cdfd57
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (936225716693692850388427471395385155964039377196975248770475669090685919630496559090474095360706038144607142799107415091544584744016879034125252934657102531511 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P05AtanShifted.hi) = N3.frac (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (936225716678068398754613857838879049725454359689364001460117778614189988584478912920920294098594979683772349647256166548914049546052390090928761303605217113161 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P05AtanShifted.lo) = N3.frac (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P05AtanPositive.lo = N3.frac (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b4261e8d6d4b817
  have hBridge46 : q11EdgeS001G007082P05AtanPositive.hi = N3.frac (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27c6a18d68538e16
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P05AtanShifted.hi) = q11EdgeS001G007082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P05AtanShifted.lo) = q11EdgeS001G007082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P05AtanValue_exact : atanI q11EdgeS001G007082P05AtanArgument = q11EdgeS001G007082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P05AtanArgument q11EdgeS001G007082P05AtanMagnitude q11EdgeS001G007082P05AtanPositive q11EdgeS001G007082P05AtanValue
    q11EdgeS001G007082P05AtanMagnitude_exact q11EdgeS001G007082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05AtanArgument = N3.frac (3825095133519224447317) (208665778975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (208665778975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208665778974999999999 rfl
  have hInt7 : (0 : Int) * 208665778975000000000 ≤ (3825095133519224447317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825095133519224447317 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P05AtanPositive.lo = N3.frac (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b4261e8d6d4b817
  have hBridge10 : q11EdgeS001G007082P05AtanPositive.hi = N3.frac (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27c6a18d68538e16
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1667187893330 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 94020860985108868724743054060914591056265398461728135166286685898783846197158366591843853986095792170766689022375344472203819862416963359166474677508274168901416527748661248 rfl
  have hInt13 : (496840088891725973839097570370075255754377608888927165104978585535503999443031540275240896106099481479694519275629851717247653188923493502784019410134564535179963497438531173 : Int) * 1099511627776 < ((1667187893330 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233645538865294932463577234591528084080620470347182650260990780047639146822949556351971482255727213960037068058793418635818827517826164485471710934188263431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P05AtanPositive.lo) = N3.frac (1667187893330) 1099511627776 := root129_rdn_cert (1667187893330 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1667187893332 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 94022962863625023844057534190422000758066091138360783192740587696083371448551145193279565752582758035872326980782035496659178051530513413585442749926138047319828135344603135 rfl
  have hInt17 : (496840088892023986605357896646451796134803940432966265369364604282252714652631337909415489275204519737541700989795113914013246818650864588511443659896114292642557196493107611 : Int) * 1099511627776 ≤ (1667187893332 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233643436986778777344262754462020674378819777670550002234536878250339621571556777750535770489240248094931430100386727611363469328712614431052742861770399552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G007082P05AtanPositive.hi) = N3.frac (1667187893332) 1099511627776 := root129_rup_cert (1667187893332 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P05AtanValue.lo = N3.frac (833593946665) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G007082P05AtanValue.hi = N3.frac (416796973333) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667187893330 : Int) * 549755813888 = (833593946665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P05AtanPositive.lo) = q11EdgeS001G007082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667187893332 : Int) * 274877906944 = (416796973333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P05AtanPositive.hi) = q11EdgeS001G007082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P05 : EV := ⟨⟨((-826309353765 : Rat) / 1099511627776), ((-413154676881 : Rat) / 549755813888)⟩, ⟨((935576111481 : Rat) / 2199023255552), ((935576111483 : Rat) / 2199023255552)⟩, ⟨((833593946665 : Rat) / 549755813888), ((416796973333 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G007082P05AtU_exact : edge q11EdgeS001G007082P05U q11EdgeS001G007082Y = q11EdgeS001G007082P05 := by
  refine q11Edge082_exact q11EdgeS001G007082P05U q11EdgeS001G007082Y q11EdgeS001G007082P05LogArgument q11EdgeS001G007082P05AtanArgument q11EdgeS001G007082P05LogValue q11EdgeS001G007082P05AtanValue q11EdgeS001G007082P05
    q11EdgeS001G007082P05LogArgument_exact q11EdgeS001G007082P05AtanArgument_exact q11EdgeS001G007082P05LogValue_exact q11EdgeS001G007082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P05U = N3.frac (3825095133519224447317) (2503321172923113102500) := rfl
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
  have hInt18 : (0 : Int) * 2503321172923113102500 ≤ (3825095133519224447317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825095133519224447317 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P05LogValue.lo = N3.frac (935576111481) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082P05LogValue.hi = N3.frac (935576111483) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935576111481 : Int) * (2199023255552 : Int) = (935576111481 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) = N3.frac (935576111481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935576111483 : Int) * (2199023255552 : Int) = (935576111483 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) = N3.frac (935576111483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P05AtanValue.lo = N3.frac (833593946665) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G007082P05AtanValue.hi = N3.frac (416796973333) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935576111481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263447144071 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263447144071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3825095133519224447317 : Int) * (-1263447144071 : Int) * (5504861475373635326846257070080000 : Int) = (-4832805522244744551537507048407507 : Int) * 2503321172923113102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4832805522244744551537507048407507) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (833593946665 : Int) * (4300673027635652599098638336 : Int) = (543570406967802588651171875 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.lo) = N3.frac (543570406967802588651171875) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4832805522244744551537507048407507 : Int) * 4300673027635652599098638336 + (543570406967802588651171875 : Int) * 5504861475373635326846257070080000) * (5504861475373635326846257070080000 : Int) = (-4137035401325957238064007048407507 : Int) * 5504861475373635326846257070080000 * 4300673027635652599098638336 := rfl
  have hBridge57 : ((q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.lo)) = N3.frac (-4137035401325957238064007048407507) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935576111483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263447144069 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263447144069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503321172923113102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3825095133519224447317 : Int) * (-1263447144069 : Int) * (5504861475373635326846257070080000 : Int) = (-4832805522237094361270468599512873 : Int) * 2503321172923113102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4832805522237094361270468599512873) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (416796973333 : Int) * (2150336513817826299549319168 : Int) = (271785203484227334605234375 : Int) * 1001328469169245241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.hi) = N3.frac (271785203484227334605234375) (2150336513817826299549319168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150336513817826299549319168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504861475373635326846257070080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4832805522237094361270468599512873 : Int) * 2150336513817826299549319168 + (271785203484227334605234375 : Int) * 5504861475373635326846257070080000) * (5504861475373635326846257070080000 : Int) = (-4137035401317472384681068599512873 : Int) * 5504861475373635326846257070080000 * 2150336513817826299549319168 := rfl
  have hBridge77 : ((q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.hi)) = N3.frac (-4137035401317472384681068599512873) (5504861475373635326846257070080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504861475373635326846257070080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-826309353765 : Int) * 5504861475373635326846257070080000 ≤ (-4137035401325957238064007048407507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2992397259979698415191866703085568 rfl
  have hInt80 : (-4137035401325957238064007048407507 : Int) * 1099511627776 < ((-826309353765 : Int)+1) * 5504861475373635326846257070080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2512464215393936911654390366994431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.lo))) = N3.frac (-826309353765) 1099511627776 := root129_rdn_cert (-826309353765 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504861475373635326846257070080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-826309353762 : Int)-1) * 5504861475373635326846257070080000 < (-4137035401317472384681068599512873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311869263747781971654969814679551 rfl
  have hInt84 : (-4137035401317472384681068599512873 : Int) * 1099511627776 ≤ (-826309353762 : Int) * 5504861475373635326846257070080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4192992211625853355191287255400448 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.hi))) = N3.frac (-826309353762) 1099511627776 := root129_rup_cert (-826309353762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P05.g.lo = N3.frac (-826309353765) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-826309353765 : Int) * 1099511627776 = (-826309353765 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.lo))) = q11EdgeS001G007082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P05.g.hi = N3.frac (-413154676881) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-826309353762 : Int) * 549755813888 = (-413154676881 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P05AtanValue.hi))) = q11EdgeS001G007082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P05.l.lo = N3.frac (935576111481) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935576111481 : Int) * 2199023255552 = (935576111481 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.lo) = q11EdgeS001G007082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P05.l.hi = N3.frac (935576111483) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935576111483 : Int) * 2199023255552 = (935576111483 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P05LogValue.hi) = q11EdgeS001G007082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P05.a.lo = N3.frac (833593946665) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833593946665 : Int) * 549755813888 = (833593946665 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G007082P05AtanValue.lo = q11EdgeS001G007082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P05.a.hi = N3.frac (416796973333) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416796973333 : Int) * 274877906944 = (416796973333 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G007082P05AtanValue.hi = q11EdgeS001G007082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P05_exact : edge (q11EdgeS001G007082X - pinnedEdge 5) q11EdgeS001G007082Y = q11EdgeS001G007082P05 := by
  rw [q11EdgeS001G007082P05U_exact]
  exact q11EdgeS001G007082P05AtU_exact

end Li2Lean.P0.Q11Data
end
