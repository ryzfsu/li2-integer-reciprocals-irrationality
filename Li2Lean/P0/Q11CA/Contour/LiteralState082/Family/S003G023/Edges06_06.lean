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
def q11EdgeS003G023082P06U : Rat := ((6908117567595591639369 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082P06LogArgument : Rat := ((50546170503744212009023864791332252950718161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082P06AtanArgument : Rat := ((6908117567595591639369 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082P06U_exact : q11EdgeS003G023082X - pinnedEdge 6 = q11EdgeS003G023082P06U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12015822690534566044369 : Int) * 32 - (32 : Int) * 5107705122938974405000) * (5107705122938974405000 : Int) = (6908117567595591639369 : Int) * 5107705122938974405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G023082X - pinnedEdge 6) = N3.frac (6908117567595591639369) (5107705122938974405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G023082P06U = N3.frac (6908117567595591639369) (5107705122938974405000) := rfl
  have hInt9 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6908117567595591639369 : Int) * 5107705122938974405000 = (6908117567595591639369 : Int) * 5107705122938974405000 := rfl
  have hBridge12 : (q11EdgeS003G023082X - pinnedEdge 6) = q11EdgeS003G023082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G023082P06LogArgument_exact : q11EdgeS003G023082P06U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082P06LogArgument := by
  have hBridge1 : q11EdgeS003G023082P06U = N3.frac (6908117567595591639369) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6908117567595591639369 : Int) * (6908117567595591639369 : Int) * (26088651622897043640572477753245104025000000 : Int) = (47722088327722833622721364791332252950718161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082P06U * q11EdgeS003G023082P06U) = N3.frac (47722088327722833622721364791332252950718161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06U ^ 2) = (q11EdgeS003G023082P06U * q11EdgeS003G023082P06U) := pow_two q11EdgeS003G023082P06U
  have hBridge8 : (q11EdgeS003G023082P06U ^ 2) = N3.frac (47722088327722833622721364791332252950718161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((47722088327722833622721364791332252950718161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (50546170503744212009023864791332252950718161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082P06U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (50546170503744212009023864791332252950718161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082P06LogArgument = N3.frac (50546170503744212009023864791332252950718161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50546170503744212009023864791332252950718161 : Int) * 26088651622897043640572477753245104025000000 = (50546170503744212009023864791332252950718161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082P06U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082P06AtanArgument_exact : q11EdgeS003G023082P06U / q11EdgeS003G023082Y = q11EdgeS003G023082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G023082P06U = N3.frac (6908117567595591639369) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6908117567595591639369 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (6908117567595591639369 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082P06U / q11EdgeS003G023082Y) = N3.frac (6908117567595591639369) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082P06AtanArgument = N3.frac (6908117567595591639369) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6908117567595591639369 : Int) * 1680500573050000000000 = (6908117567595591639369 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082P06U / q11EdgeS003G023082Y) = q11EdgeS003G023082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082P06LogK : Int := 1
def q11EdgeS003G023082P06LogDown : Rat := ((1065139414097 : Rat) / 1099511627776)
def q11EdgeS003G023082P06LogUp : Rat := ((532569707049 : Rat) / 549755813888)
def q11EdgeS003G023082P06LogY : Rat := ((-34372213679 : Rat) / 2164651041873)
theorem q11EdgeS003G023082P06LogK_exact : logRed q11EdgeS003G023082P06LogArgument = q11EdgeS003G023082P06LogK := by
  have hBridge1 : q11EdgeS003G023082P06LogArgument = N3.frac (50546170503744212009023864791332252950718161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3688139498652366084829671385997939802331441 : Int) * 50546170503744212009023864791332252950718161 + (-7145686585690043672461370228211524351857884 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082P06LogArgument.num = (50546170503744212009023864791332252950718161 : Int) ∧ q11EdgeS003G023082P06LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (3688139498652366084829671385997939802331441) (-7145686585690043672461370228211524351857884) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50546170503744212009023864791332252950718161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50546170503744212009023864791332252950718161 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50546170503744212009023864791332252950718161 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52177303245794087281144955506490208050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50546170503744212009023864791332252950718161 : Int) * 1 * (52177303245794087281144955506490208050000000 : Int) = (50546170503744212009023864791332252950718161 : Int) * 26088651622897043640572477753245104025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082P06LogArgument / pow2z (1 : Int)) = N3.frac (50546170503744212009023864791332252950718161) (52177303245794087281144955506490208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52177303245794087281144955506490208050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52177303245794087281144955506490208049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50546170503744212009023864791332252950718161 : Int) * 3 ≤ (4 : Int) * 52177303245794087281144955506490208050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57070701471943713097508227651964073347845517 rfl
  have hBridge42 : (q11EdgeS003G023082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52177303245794087281144955506490208050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52177303245794087281144955506490208049999999 rfl
  have hInt45 : (2 : Int) * 52177303245794087281144955506490208050000000 ≤ (50546170503744212009023864791332252950718161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47283905019644461464781683361016342752154483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G023082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G023082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50546170503744212009023864791332252950718161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G023082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G023082P06LogDown_exact : rdn (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK) = q11EdgeS003G023082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogArgument = N3.frac (50546170503744212009023864791332252950718161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52177303245794087281144955506490208050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50546170503744212009023864791332252950718161 : Int) * 1 * (52177303245794087281144955506490208050000000 : Int) = (50546170503744212009023864791332252950718161 : Int) * 26088651622897043640572477753245104025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK) = N3.frac (50546170503744212009023864791332252950718161) (52177303245794087281144955506490208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52177303245794087281144955506490208050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1065139414097 : Int) * 52177303245794087281144955506490208050000000 ≤ (50546170503744212009023864791332252950718161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28425942634659154038145934248871428465239936 rfl
  have hInt18 : (50546170503744212009023864791332252950718161 : Int) * 1099511627776 < ((1065139414097 : Int)+1) * 52177303245794087281144955506490208050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23751360611134933242999021257618779584760063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK)) = N3.frac (1065139414097) 1099511627776 := root129_rdn_cert (1065139414097 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P06LogDown = N3.frac (1065139414097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065139414097 : Int) * 1099511627776 = (1065139414097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK)) = q11EdgeS003G023082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P06LogUp_exact : rup (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK) = q11EdgeS003G023082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogArgument = N3.frac (50546170503744212009023864791332252950718161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52177303245794087281144955506490208050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50546170503744212009023864791332252950718161 : Int) * 1 * (52177303245794087281144955506490208050000000 : Int) = (50546170503744212009023864791332252950718161 : Int) * 26088651622897043640572477753245104025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK) = N3.frac (50546170503744212009023864791332252950718161) (52177303245794087281144955506490208050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52177303245794087281144955506490208050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1065139414098 : Int)-1) * 52177303245794087281144955506490208050000000 < (50546170503744212009023864791332252950718161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28425942634659154038145934248871428465239935 rfl
  have hInt18 : (50546170503744212009023864791332252950718161 : Int) * 1099511627776 ≤ (1065139414098 : Int) * 52177303245794087281144955506490208050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23751360611134933242999021257618779584760064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK)) = N3.frac (1065139414098) 1099511627776 := root129_rup_cert (1065139414098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082P06LogUp = N3.frac (532569707049) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1065139414098 : Int) * 549755813888 = (532569707049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082P06LogArgument / pow2z q11EdgeS003G023082P06LogK)) = q11EdgeS003G023082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082P06LogY_exact : logCoordinate q11EdgeS003G023082P06LogDown = q11EdgeS003G023082P06LogY := by
  have hBridge1 : q11EdgeS003G023082P06LogDown = N3.frac (1065139414097) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1065139414097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-34372213679 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082P06LogDown - (1 : Rat)) = N3.frac (-34372213679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1065139414097 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2164651041873 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082P06LogDown + (1 : Rat)) = N3.frac (2164651041873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34372213679 : Int) * 1099511627776 * (2164651041873 : Int) = (-34372213679 : Int) * 1099511627776 * (2164651041873 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082P06LogDown - (1 : Rat)) / (q11EdgeS003G023082P06LogDown + (1 : Rat))) = N3.frac (-34372213679) (2164651041873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082P06LogDown = ((q11EdgeS003G023082P06LogDown - (1 : Rat)) / (q11EdgeS003G023082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082P06LogDown = N3.frac (-34372213679) (2164651041873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt23 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34372213679 : Int) * 2164651041873 = (-34372213679 : Int) * 2164651041873 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082P06LogDown = q11EdgeS003G023082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082P06LogH0 : Rat := ((289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276 : Rat) / 289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955)
def q11EdgeS003G023082P06LogH1 : Rat := ((20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081 : Rat) / 61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395)
def q11EdgeS003G023082P06LogH2 : Rat := ((2641040513843974719011313978708541219728863360808732133189346428713404524576 : Rat) / 13202824288025116242683143814006340633715847985015061938672417679207211671755)
def q11EdgeS003G023082P06LogH3 : Rat := ((80520819685476061124096975646006592406300994933245 : Rat) / 563535201382053619565946326527170227891896818883119)
def q11EdgeS003G023082P06LogH4 : Rat := ((1909388463168861552046844 : Rat) / 17180951821300169464276473)
def q11EdgeS003G023082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P06LogP1 : Rat := ((1181449073194834715041 : Rat) / 4685714133081864399348129)
def q11EdgeS003G023082P06LogP2 : Rat := ((1395821912552933915984777780171107671631681 : Rat) / 21955916936963128035036869864694943943840135800641)
def q11EdgeS003G023082P06LogP3 : Rat := ((1649092504930705403050710090843551353725784218305400567142813921 : Rat) / 102879150296299607085842679070179277665318295987130352768875981915900350689)
def q11EdgeS003G023082P06LogP4 : Rat := ((1948318811562930295944775683473363687509429412230558092772339420987575170848922885761 : Rat) / 482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881)
def q11EdgeS003G023082P06LogP5 : Rat := ((2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201 : Rat) / 2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649)
def q11EdgeS003G023082P06LogP6 : Rat := ((2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241 : Rat) / 10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721)
theorem q11EdgeS003G023082P06LogH6_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 6 0 = q11EdgeS003G023082P06LogH6 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082P06LogH5_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 5 1 = q11EdgeS003G023082P06LogH5 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181449073194834715041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4685714133081864399348129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH6)) = q11EdgeS003G023082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 5 0 q11EdgeS003G023082P06LogH6 q11EdgeS003G023082P06LogH5 q11EdgeS003G023082P06LogH6_exact hBridge32
theorem q11EdgeS003G023082P06LogH4_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 4 2 = q11EdgeS003G023082P06LogH4 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH4 = N3.frac (1909388463168861552046844) (17180951821300169464276473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51542855463900508392829419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181449073194834715041 : Int) * (1 : Int) * (51542855463900508392829419 : Int) = (1181449073194834715041 : Int) * 4685714133081864399348129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH5) = N3.frac (1181449073194834715041) (51542855463900508392829419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51542855463900508392829419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17180951821300169464276473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51542855463900508392829419 + (1181449073194834715041 : Int) * 9) * (17180951821300169464276473 : Int) = (1909388463168861552046844 : Int) * 9 * 51542855463900508392829419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH5)) = N3.frac (1909388463168861552046844) (17180951821300169464276473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17180951821300169464276473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17180951821300169464276473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1909388463168861552046844 : Int) * 17180951821300169464276473 = (1909388463168861552046844 : Int) * 17180951821300169464276473 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH5)) = q11EdgeS003G023082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 4 1 q11EdgeS003G023082P06LogH5 q11EdgeS003G023082P06LogH4 q11EdgeS003G023082P06LogH5_exact hBridge32
theorem q11EdgeS003G023082P06LogH3_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 3 3 = q11EdgeS003G023082P06LogH3 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH3 = N3.frac (80520819685476061124096975646006592406300994933245) (563535201382053619565946326527170227891896818883119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P06LogH4 = N3.frac (1909388463168861552046844) (17180951821300169464276473) := rfl
  have hInt19 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17180951821300169464276473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80505028768864802795135189503881461127413831269017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181449073194834715041 : Int) * (1909388463168861552046844 : Int) * (80505028768864802795135189503881461127413831269017 : Int) = (2255845230179761280255163160733039841023380604 : Int) * 4685714133081864399348129 * 17180951821300169464276473 := rfl
  have hBridge23 : ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH4) = N3.frac (2255845230179761280255163160733039841023380604) (80505028768864802795135189503881461127413831269017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80505028768864802795135189503881461127413831269017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563535201382053619565946326527170227891896818883119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80505028768864802795135189503881461127413831269017 + (2255845230179761280255163160733039841023380604 : Int) * 7) * (563535201382053619565946326527170227891896818883119 : Int) = (80520819685476061124096975646006592406300994933245 : Int) * 7 * 80505028768864802795135189503881461127413831269017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH4)) = N3.frac (80520819685476061124096975646006592406300994933245) (563535201382053619565946326527170227891896818883119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563535201382053619565946326527170227891896818883119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563535201382053619565946326527170227891896818883119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80520819685476061124096975646006592406300994933245 : Int) * 563535201382053619565946326527170227891896818883119 = (80520819685476061124096975646006592406300994933245 : Int) * 563535201382053619565946326527170227891896818883119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH4)) = q11EdgeS003G023082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 3 2 q11EdgeS003G023082P06LogH4 q11EdgeS003G023082P06LogH3 q11EdgeS003G023082P06LogH4_exact hBridge32
theorem q11EdgeS003G023082P06LogH2_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 2 4 = q11EdgeS003G023082P06LogH2 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH2 = N3.frac (2641040513843974719011313978708541219728863360808732133189346428713404524576) (13202824288025116242683143814006340633715847985015061938672417679207211671755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P06LogH3 = N3.frac (80520819685476061124096975646006592406300994933245) (563535201382053619565946326527170227891896818883119) := rfl
  have hInt19 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563535201382053619565946326527170227891896818883119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2640564857605023248536628762801268126743169597003012387734483535841442334351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181449073194834715041 : Int) * (80520819685476061124096975646006592406300994933245 : Int) * (2640564857605023248536628762801268126743169597003012387734483535841442334351 : Int) = (95131247790294094937043181454618597138752761143949090972578574392438045 : Int) * 4685714133081864399348129 * 563535201382053619565946326527170227891896818883119 := rfl
  have hBridge23 : ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH3) = N3.frac (95131247790294094937043181454618597138752761143949090972578574392438045) (2640564857605023248536628762801268126743169597003012387734483535841442334351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2640564857605023248536628762801268126743169597003012387734483535841442334351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13202824288025116242683143814006340633715847985015061938672417679207211671755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2640564857605023248536628762801268126743169597003012387734483535841442334351 + (95131247790294094937043181454618597138752761143949090972578574392438045 : Int) * 5) * (13202824288025116242683143814006340633715847985015061938672417679207211671755 : Int) = (2641040513843974719011313978708541219728863360808732133189346428713404524576 : Int) * 5 * 2640564857605023248536628762801268126743169597003012387734483535841442334351 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH3)) = N3.frac (2641040513843974719011313978708541219728863360808732133189346428713404524576) (13202824288025116242683143814006340633715847985015061938672417679207211671755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13202824288025116242683143814006340633715847985015061938672417679207211671755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13202824288025116242683143814006340633715847985015061938672417679207211671755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2641040513843974719011313978708541219728863360808732133189346428713404524576 : Int) * 13202824288025116242683143814006340633715847985015061938672417679207211671755 = (2641040513843974719011313978708541219728863360808732133189346428713404524576 : Int) * 13202824288025116242683143814006340633715847985015061938672417679207211671755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH3)) = q11EdgeS003G023082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 2 3 q11EdgeS003G023082P06LogH3 q11EdgeS003G023082P06LogH2 q11EdgeS003G023082P06LogH3_exact hBridge32
theorem q11EdgeS003G023082P06LogH1_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 1 5 = q11EdgeS003G023082P06LogH1 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH1 = N3.frac (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081) (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P06LogH2 = N3.frac (2641040513843974719011313978708541219728863360808732133189346428713404524576) (13202824288025116242683143814006340633715847985015061938672417679207211671755) := rfl
  have hInt19 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13202824288025116242683143814006340633715847985015061938672417679207211671755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181449073194834715041 : Int) * (2641040513843974719011313978708541219728863360808732133189346428713404524576 : Int) * (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) = (3120254867350973974337879406570525165527613498709816769247860764153758728169728108850725041347616 : Int) * 4685714133081864399348129 * 13202824288025116242683143814006340633715847985015061938672417679207211671755 := rfl
  have hBridge23 : ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH2) = N3.frac (3120254867350973974337879406570525165527613498709816769247860764153758728169728108850725041347616) (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 + (3120254867350973974337879406570525165527613498709816769247860764153758728169728108850725041347616 : Int) * 3) * (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) = (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081 : Int) * 3 * 61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH2)) = N3.frac (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081) (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081 : Int) * 61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 = (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081 : Int) * 61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH2)) = q11EdgeS003G023082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 1 4 q11EdgeS003G023082P06LogH2 q11EdgeS003G023082P06LogH1 q11EdgeS003G023082P06LogH2_exact hBridge32
theorem q11EdgeS003G023082P06LogH0_exact : hsum (q11EdgeS003G023082P06LogY ^ 2) 0 6 = q11EdgeS003G023082P06LogH0 := by
  have hBridge1 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt2 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge6 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge8 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082P06LogH0 = N3.frac (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276) (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082P06LogH1 = N3.frac (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081) (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395) := rfl
  have hInt19 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1181449073194834715041 : Int) * (20624673709199281346423114501019678214241448360318472594919651284588418023627610957320095972481813081 : Int) * (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) = (24367001638679364943943226974414890699395738472280877771297492819699783742875207083332943936928741685727989742191661251321 : Int) * 4685714133081864399348129 * 61864660362995791117346329864839323067227762240459288334451210271472792794698323687633735742321396395 := rfl
  have hBridge23 : ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH1) = N3.frac (24367001638679364943943226974414890699395738472280877771297492819699783742875207083332943936928741685727989742191661251321) (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 + (24367001638679364943943226974414890699395738472280877771297492819699783742875207083332943936928741685727989742191661251321 : Int) * 1) * (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) = (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276 : Int) * 1 * 289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH1)) = N3.frac (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276) (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276 : Int) * 289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 = (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276 : Int) * 289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082P06LogY ^ 2) * q11EdgeS003G023082P06LogH1)) = q11EdgeS003G023082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 0 5 q11EdgeS003G023082P06LogH1 q11EdgeS003G023082P06LogH0 q11EdgeS003G023082P06LogH1_exact hBridge32
theorem q11EdgeS003G023082P06LogP0_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P06LogP0 := by
  have hBridge1 : q11EdgeS003G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082P06LogP1_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P06LogP1 := by
  have hBridge1 : q11EdgeS003G023082P06LogP1 = N3.frac (1181449073194834715041) (4685714133081864399348129) := rfl
  have hBridge2 : q11EdgeS003G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt4 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge8 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge10 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1181449073194834715041 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 1 * 4685714133081864399348129 := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogP0 * (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1181449073194834715041 : Int) * 4685714133081864399348129 = (1181449073194834715041 : Int) * 4685714133081864399348129 := rfl
  have hBridge19 : (q11EdgeS003G023082P06LogP0 * (q11EdgeS003G023082P06LogY ^ 2)) = q11EdgeS003G023082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 0 q11EdgeS003G023082P06LogP0 q11EdgeS003G023082P06LogP1 q11EdgeS003G023082P06LogP0_exact hBridge19
theorem q11EdgeS003G023082P06LogP2_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P06LogP2 := by
  have hBridge1 : q11EdgeS003G023082P06LogP2 = N3.frac (1395821912552933915984777780171107671631681) (21955916936963128035036869864694943943840135800641) := rfl
  have hBridge2 : q11EdgeS003G023082P06LogP1 = N3.frac (1181449073194834715041) (4685714133081864399348129) := rfl
  have hBridge3 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt4 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge8 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge10 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge9.trans hBridge8
  have hInt11 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21955916936963128035036869864694943943840135800641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1181449073194834715041 : Int) * (1181449073194834715041 : Int) * (21955916936963128035036869864694943943840135800641 : Int) = (1395821912552933915984777780171107671631681 : Int) * 4685714133081864399348129 * 4685714133081864399348129 := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogP1 * (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (1395821912552933915984777780171107671631681) (21955916936963128035036869864694943943840135800641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21955916936963128035036869864694943943840135800641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21955916936963128035036869864694943943840135800641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1395821912552933915984777780171107671631681 : Int) * 21955916936963128035036869864694943943840135800641 = (1395821912552933915984777780171107671631681 : Int) * 21955916936963128035036869864694943943840135800641 := rfl
  have hBridge19 : (q11EdgeS003G023082P06LogP1 * (q11EdgeS003G023082P06LogY ^ 2)) = q11EdgeS003G023082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 1 q11EdgeS003G023082P06LogP1 q11EdgeS003G023082P06LogP2 q11EdgeS003G023082P06LogP1_exact hBridge19
theorem q11EdgeS003G023082P06LogP3_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P06LogP3 := by
  have hBridge1 : q11EdgeS003G023082P06LogP3 = N3.frac (1649092504930705403050710090843551353725784218305400567142813921) (102879150296299607085842679070179277665318295987130352768875981915900350689) := rfl
  have hBridge2 : q11EdgeS003G023082P06LogP2 = N3.frac (1395821912552933915984777780171107671631681) (21955916936963128035036869864694943943840135800641) := rfl
  have hBridge3 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt4 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge8 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge10 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge9.trans hBridge8
  have hInt11 : (21955916936963128035036869864694943943840135800641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102879150296299607085842679070179277665318295987130352768875981915900350689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1395821912552933915984777780171107671631681 : Int) * (1181449073194834715041 : Int) * (102879150296299607085842679070179277665318295987130352768875981915900350689 : Int) = (1649092504930705403050710090843551353725784218305400567142813921 : Int) * 21955916936963128035036869864694943943840135800641 * 4685714133081864399348129 := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogP2 * (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (1649092504930705403050710090843551353725784218305400567142813921) (102879150296299607085842679070179277665318295987130352768875981915900350689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102879150296299607085842679070179277665318295987130352768875981915900350689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102879150296299607085842679070179277665318295987130352768875981915900350689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1649092504930705403050710090843551353725784218305400567142813921 : Int) * 102879150296299607085842679070179277665318295987130352768875981915900350689 = (1649092504930705403050710090843551353725784218305400567142813921 : Int) * 102879150296299607085842679070179277665318295987130352768875981915900350689 := rfl
  have hBridge19 : (q11EdgeS003G023082P06LogP2 * (q11EdgeS003G023082P06LogY ^ 2)) = q11EdgeS003G023082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 2 q11EdgeS003G023082P06LogP2 q11EdgeS003G023082P06LogP3 q11EdgeS003G023082P06LogP2_exact hBridge19
theorem q11EdgeS003G023082P06LogP4_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P06LogP4 := by
  have hBridge1 : q11EdgeS003G023082P06LogP4 = N3.frac (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761) (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881) := rfl
  have hBridge2 : q11EdgeS003G023082P06LogP3 = N3.frac (1649092504930705403050710090843551353725784218305400567142813921) (102879150296299607085842679070179277665318295987130352768875981915900350689) := rfl
  have hBridge3 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt4 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge8 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge10 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge9.trans hBridge8
  have hInt11 : (102879150296299607085842679070179277665318295987130352768875981915900350689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1649092504930705403050710090843551353725784218305400567142813921 : Int) * (1181449073194834715041 : Int) * (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 : Int) = (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761 : Int) * 102879150296299607085842679070179277665318295987130352768875981915900350689 * 4685714133081864399348129 := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogP3 * (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761) (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761 : Int) * 482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 = (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761 : Int) * 482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 := rfl
  have hBridge19 : (q11EdgeS003G023082P06LogP3 * (q11EdgeS003G023082P06LogY ^ 2)) = q11EdgeS003G023082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 3 q11EdgeS003G023082P06LogP3 q11EdgeS003G023082P06LogP4 q11EdgeS003G023082P06LogP3_exact hBridge19
theorem q11EdgeS003G023082P06LogP5_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P06LogP5 := by
  have hBridge1 : q11EdgeS003G023082P06LogP5 = N3.frac (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201) (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649) := rfl
  have hBridge2 : q11EdgeS003G023082P06LogP4 = N3.frac (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761) (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881) := rfl
  have hBridge3 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt4 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge8 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge10 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge9.trans hBridge8
  have hInt11 : (482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1948318811562930295944775683473363687509429412230558092772339420987575170848922885761 : Int) * (1181449073194834715041 : Int) * (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 : Int) = (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201 : Int) * 482062288542824346368932440505241478445930614860721727281438002115372411387259665098444694096010881 * 4685714133081864399348129 := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogP4 * (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201) (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201 : Int) * 2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 = (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201 : Int) * 2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 := rfl
  have hBridge19 : (q11EdgeS003G023082P06LogP4 * (q11EdgeS003G023082P06LogY ^ 2)) = q11EdgeS003G023082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 4 q11EdgeS003G023082P06LogP4 q11EdgeS003G023082P06LogP5 q11EdgeS003G023082P06LogP4_exact hBridge19
theorem q11EdgeS003G023082P06LogP6_exact : (q11EdgeS003G023082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P06LogP6 := by
  have hBridge1 : q11EdgeS003G023082P06LogP6 = N3.frac (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241) (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721) := rfl
  have hBridge2 : q11EdgeS003G023082P06LogP5 = N3.frac (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201) (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649) := rfl
  have hBridge3 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hInt4 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge8 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge10 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge9.trans hBridge8
  have hInt11 : (2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2301839454209085819767454190481893116962075885008384371510973315164822622892321709644735130062027831431201 : Int) * (1181449073194834715041 : Int) * (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 : Int) = (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241 : Int) * 2258806078450899755217336731923777039522546889953760398533982547006269424691268170250450390388600614691446404981475690991649 * 4685714133081864399348129 := rfl
  have hBridge15 : (q11EdgeS003G023082P06LogP5 * (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241) (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241 : Int) * 10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 = (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241 : Int) * 10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 := rfl
  have hBridge19 : (q11EdgeS003G023082P06LogP5 * (q11EdgeS003G023082P06LogY ^ 2)) = q11EdgeS003G023082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06LogY ^ 2) 5 q11EdgeS003G023082P06LogP5 q11EdgeS003G023082P06LogP6 q11EdgeS003G023082P06LogP5_exact hBridge19
def q11EdgeS003G023082P06LogPositive : QI := ⟨((363601222003 : Rat) / 549755813888), ((90900305501 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082P06LogPositive_exact : logPos q11EdgeS003G023082P06LogArgument q11EdgeS003G023082P06LogK = q11EdgeS003G023082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082P06LogArgument q11EdgeS003G023082P06LogK q11EdgeS003G023082P06LogDown q11EdgeS003G023082P06LogUp q11EdgeS003G023082P06LogY q11EdgeS003G023082P06LogH0 q11EdgeS003G023082P06LogP6 q11EdgeS003G023082P06LogPositive
    q11EdgeS003G023082P06LogDown_exact q11EdgeS003G023082P06LogUp_exact q11EdgeS003G023082P06LogY_exact q11EdgeS003G023082P06LogH0_exact q11EdgeS003G023082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P06LogDown = N3.frac (1065139414097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P06LogUp = N3.frac (532569707049) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082P06LogY = N3.frac (-34372213679) (2164651041873) := rfl
  have hBridge7 : q11EdgeS003G023082P06LogH0 = N3.frac (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276) (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955) := rfl
  have hBridge8 : q11EdgeS003G023082P06LogP6 = N3.frac (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241) (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1065139414097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1065139414096 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2164651041873 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2164651041872 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34372213679 : Int) * 1 < (0 : Int) * 2164651041873 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34372213678 rfl
  have hBridge16 : q11EdgeS003G023082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082P06LogY) = N3.frac (34372213679) (2164651041873) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34372213679) (2164651041873))
  have hInt18 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34372213679 : Int) * (289904480402837481284502157157192468296092913282538198689632391025290942619122290389224466377140674293754683295698238671846276 : Int) * (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) = (-9964658746905797904621071536943458712002738656185020264839802346280982172847799276690311437409830257867078389446711801132641360112409404 : Int) * 2164651041873 * 289880113401198801919558213930218053405393517544065917811861093532471242835379415182141133433203745552068955305956047010594955 := rfl
  have hBridge22 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0) = N3.frac (-9964658746905797904621071536943458712002738656185020264839802346280982172847799276690311437409830257867078389446711801132641360112409404) (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9964658746905797904621071536943458712002738656185020264839802346280982172847799276690311437409830257867078389446711801132641360112409404 : Int) * (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) = (-19929317493811595809242143073886917424005477312370040529679604692561964345695598553380622874819660515734156778893423602265282720224818808 : Int) * 1 * 627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) = N3.frac (-19929317493811595809242143073886917424005477312370040529679604692561964345695598553380622874819660515734156778893423602265282720224818808) (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22910925445176239899188200506345680894823524721835862912337151057077587440443771585897564129081324662357568836498057584738528863145574242279996871576649696892433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34372213679 : Int) * (2719506089818628624072662032642303868408486110412335651608753485448354894490255362356083182267847124356149949918182230031394241 : Int) * (22910925445176239899188200506345680894823524721835862912337151057077587440443771585897564129081324662357568836498057584738528863145574242279996871576649696892433 : Int) = (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * 2164651041873 * 10584119565688603532444400872150422019655317874709935940993722960351311098950048732826757541712962559881795063762081222251948163371254210233182774721 := rfl
  have hBridge32 : ((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) = N3.frac (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639) (22910925445176239899188200506345680894823524721835862912337151057077587440443771585897564129081324662357568836498057584738528863145574242279996871576649696892433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2164651041873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34372213679 : Int) * (-34372213679 : Int) * (4685714133081864399348129 : Int) = (1181449073194834715041 : Int) * 2164651041873 * 2164651041873 := rfl
  have hBridge37 : (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) = N3.frac (1181449073194834715041) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082P06LogY ^ 2) = (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogY) := pow_two q11EdgeS003G023082P06LogY
  have hBridge39 : (q11EdgeS003G023082P06LogY ^ 2) = N3.frac (1181449073194834715041) (4685714133081864399348129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4685714133081864399348129 - (1181449073194834715041 : Int) * 1) * (4685714133081864399348129 : Int) = (4684532684008669564633088 : Int) * 1 * 4685714133081864399348129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2)) = N3.frac (4684532684008669564633088) (4685714133081864399348129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22910925445176239899188200506345680894823524721835862912337151057077587440443771585897564129081324662357568836498057584738528863145574242279996871576649696892433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4685714133081864399348129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22905148718115121397896585012669881899157687311133595470063781728494306878040025252906311742750366586408924836933482064516099862638495716495773099537566611275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4684532684008669564633088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * 4685714133081864399348129 * (22905148718115121397896585012669881899157687311133595470063781728494306878040025252906311742750366586408924836933482064516099862638495716495773099537566611275776 : Int) = (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * 22910925445176239899188200506345680894823524721835862912337151057077587440443771585897564129081324662357568836498057584738528863145574242279996871576649696892433 * (4684532684008669564633088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))) = N3.frac (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639) (22905148718115121397896585012669881899157687311133595470063781728494306878040025252906311742750366586408924836933482064516099862638495716495773099537566611275776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22905148718115121397896585012669881899157687311133595470063781728494306878040025252906311742750366586408924836933482064516099862638495716495773099537566611275776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * (11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 : Int) = (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * 1 * 22905148718115121397896585012669881899157687311133595470063781728494306878040025252906311742750366586408924836933482064516099862638495716495773099537566611275776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2)))) = N3.frac (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639) (11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G023082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G023082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((532569707049 : Int) * 1099511627776 - (1065139414097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G023082P06LogUp - q11EdgeS003G023082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1065139414097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1065139414097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1065139414097 : Int) = (1 : Int) * 1099511627776 * (1065139414097 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082P06LogUp - q11EdgeS003G023082P06LogDown) / q11EdgeS003G023082P06LogDown) = N3.frac (1) (1065139414097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19929317493811595809242143073886917424005477312370040529679604692561964345695598553380622874819660515734156778893423602265282720224818808 : Int) * 11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 - (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * 627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715) * (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) = (-12730846250419931838098477934258362892700718981757062124189487909555085663194106254992718097218242302463440600574514815158369030861166084843398376184100216454061 : Int) * 627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 * 11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) = N3.frac (-12730846250419931838098477934258362892700718981757062124189487909555085663194106254992718097218242302463440600574514815158369030861166084843398376184100216454061) (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12730846250419931838098477934258362892700718981757062124189487909555085663194106254992718097218242302463440600574514815158369030861166084843398376184100216454061 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080) * (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 : Int) = (25282892293860011232943522359761107273928797948274685613017189255816331789376010839628697119039212759377940529908056032916342107486288709908198991894056456672290107570695370211 : Int) * 400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogK : Rat) * L2.lo)) = N3.frac (25282892293860011232943522359761107273928797948274685613017189255816331789376010839628697119039212759377940529908056032916342107486288709908198991894056456672290107570695370211) (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19929317493811595809242143073886917424005477312370040529679604692561964345695598553380622874819660515734156778893423602265282720224818808 : Int) * 11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 + (93475444420587669421371302608331741539784782243996387814565774908666871552444557098178864026408745169675271376352908177899813729942022639 : Int) * 627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715) * (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) = (-12730846250419931838091934653148921755841222990574478902281702974798005916047086650749111416209571183466568080092666202996491761864821381270945389223004274869331 : Int) * 627489289492168376222371040119921531422059033389322593180035104512216977760015237699279238549113601261572053673776428643828936410347550715 * 11452574359057560698948292506334940949578843655566797735031890864247153439020012626453155871375183293204462418466741032258049931319247858247886549768783305637888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) = N3.frac (-12730846250419931838091934653148921755841222990574478902281702974798005916047086650749111416209571183466568080092666202996491761864821381270945389223004274869331) (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1065139414097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12730846250419931838091934653148921755841222990574478902281702974798005916047086650749111416209571183466568080092666202996491761864821381270945389223004274869331 : Int) * 1065139414097 + (1 : Int) * 400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080) * (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) = (-12730846250043605418036549338379396325258406376796701342349634310016903824781423029824338210233590414325242059595364841601092582623034327083764282072161895236691 : Int) * 400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 * 1065139414097 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogUp - q11EdgeS003G023082P06LogDown) / q11EdgeS003G023082P06LogDown)) = N3.frac (-12730846250043605418036549338379396325258406376796701342349634310016903824781423029824338210233590414325242059595364841601092582623034327083764282072161895236691) (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12730846250043605418036549338379396325258406376796701342349634310016903824781423029824338210233590414325242059595364841601092582623034327083764282072161895236691 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080) * (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 : Int) = (25282892293895900517121566554788075389917100450208935845244048646788757227221126444545940147427269736656083363281820203450421910274495544118467569632638304459770083198776445469 : Int) * 400840102567014624463190237721722933235259527944837920726116180248650370365700441925860455498131415262156184646335936129031747596173675038676029241907415697326080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogUp - q11EdgeS003G023082P06LogDown) / q11EdgeS003G023082P06LogDown)) + ((q11EdgeS003G023082P06LogK : Rat) * L2.hi)) = N3.frac (25282892293895900517121566554788075389917100450208935845244048646788757227221126444545940147427269736656083363281820203450421910274495544118467569632638304459770083198776445469) (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (727202444006 : Int) * 38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 ≤ (25282892293860011232943522359761107273928797948274685613017189255816331789376010839628697119039212759377940529908056032916342107486288709908198991894056456672290107570695370211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14367979361695923438556637942078038705692659334698060385337943066396007809183234920592770143601342203999752306884601712397675989815945453883710191336446320757407496923550580736 rfl
  have hInt115 : (25282892293860011232943522359761107273928797948274685613017189255816331789376010839628697119039212759377940529908056032916342107486288709908198991894056456672290107570695370211 : Int) * 1099511627776 < ((727202444006 : Int)+1) * 38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23859111718684957342921312890453216371217314567511976915355204616618897201583790256968079570499630473436712445916905868267125378532526668182408930396972687242592503076449419263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogK : Rat) * L2.lo))) = N3.frac (727202444006) 1099511627776 := root129_rdn_cert (727202444006 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((727202444008 : Int)-1) * 38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 < (25282892293895900517121566554788075389917100450208935845244048646788757227221126444545940147427269736656083363281820203450421910274495544118467569632638304459770083198776445469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15601573547631857731248004537897238505603546794348205361008288079253675331873001656172224914425442155579468510355633377679234280167640695310115528220999428593638529147489746943 rfl
  have hInt119 : (25282892293895900517121566554788075389917100450208935845244048646788757227221126444545940147427269736656083363281820203450421910274495544118467569632638304459770083198776445469 : Int) * 1099511627776 ≤ (727202444008 : Int) * 38227091080380880781477950832531255076909973902210037300693147683014905010767025177560849714100972677436464752801507580664801368348472122066119121733419008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22625517532749023050229946294634016571306427107861831939684859603761229678894023521388624799675530521856996242445874202985567088180831426756003593512419579406361470852510253056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogUp - q11EdgeS003G023082P06LogDown) / q11EdgeS003G023082P06LogDown)) + ((q11EdgeS003G023082P06LogK : Rat) * L2.hi))) = N3.frac (727202444008) 1099511627776 := root129_rup_cert (727202444008 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082P06LogPositive.lo = N3.frac (363601222003) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G023082P06LogPositive.hi = N3.frac (90900305501) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (727202444006 : Int) * 549755813888 = (363601222003 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogK : Rat) * L2.lo))) = q11EdgeS003G023082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (727202444008 : Int) * 137438953472 = (90900305501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082P06LogY * q11EdgeS003G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082P06LogY) * q11EdgeS003G023082P06LogP6) / ((1 : Rat) - (q11EdgeS003G023082P06LogY ^ 2))))) + ((q11EdgeS003G023082P06LogUp - q11EdgeS003G023082P06LogDown) / q11EdgeS003G023082P06LogDown)) + ((q11EdgeS003G023082P06LogK : Rat) * L2.hi))) = q11EdgeS003G023082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082P06LogValue : QI := ⟨((363601222003 : Rat) / 549755813888), ((90900305501 : Rat) / 137438953472)⟩
theorem q11EdgeS003G023082P06LogValue_exact : logI q11EdgeS003G023082P06LogArgument = q11EdgeS003G023082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082P06LogArgument q11EdgeS003G023082P06LogK q11EdgeS003G023082P06LogPositive q11EdgeS003G023082P06LogValue q11EdgeS003G023082P06LogK_exact q11EdgeS003G023082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P06LogArgument = N3.frac (50546170503744212009023864791332252950718161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (50546170503744212009023864791332252950718161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50546170503744212009023864791332252950718160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P06LogPositive.lo = N3.frac (363601222003) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G023082P06LogPositive.hi = N3.frac (90900305501) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G023082P06LogValue.lo = N3.frac (363601222003) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G023082P06LogValue.hi = N3.frac (90900305501) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (363601222003 : Int) * 549755813888 = (363601222003 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G023082P06LogPositive.lo = q11EdgeS003G023082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90900305501 : Int) * 137438953472 = (90900305501 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G023082P06LogPositive.hi = q11EdgeS003G023082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082P06AtanMagnitude : Rat := ((6908117567595591639369 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082P06AtanReduced : Rat := ((1680500573050000000000 : Rat) / 6908117567595591639369)
def q11EdgeS003G023082P06AtanRatio : Rat := ((-186115275395591639369 : Rat) / 29312970843432366557476)
def q11EdgeS003G023082P06AtanDown : Rat := ((-6981070275 : Rat) / 1099511627776)
def q11EdgeS003G023082P06AtanUp : Rat := ((-3490535137 : Rat) / 549755813888)
def q11EdgeS003G023082P06AtanIndex : Nat := 1
theorem q11EdgeS003G023082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082P06AtanArgument = q11EdgeS003G023082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082P06AtanArgument = N3.frac (6908117567595591639369) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (6908117567595591639369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6908117567595591639369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082P06AtanMagnitude = N3.frac (6908117567595591639369) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6908117567595591639369 : Int) * 1680500573050000000000 = (6908117567595591639369 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082P06AtanArgument = q11EdgeS003G023082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082P06AtanMagnitude = q11EdgeS003G023082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G023082P06AtanMagnitude = N3.frac (6908117567595591639369) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (6908117567595591639369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5227616994545591639368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (6908117567595591639369 : Int) = (1680500573050000000000 : Int) * 1 * (6908117567595591639369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082P06AtanMagnitude) = N3.frac (1680500573050000000000) (6908117567595591639369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082P06AtanReduced = N3.frac (1680500573050000000000) (6908117567595591639369) := rfl
  have hInt14 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 6908117567595591639369 = (1680500573050000000000 : Int) * 6908117567595591639369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082P06AtanMagnitude) = q11EdgeS003G023082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082P06AtanIndex_exact : atIdx q11EdgeS003G023082P06AtanReduced = q11EdgeS003G023082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G023082P06AtanReduced = N3.frac (1680500573050000000000) (6908117567595591639369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6908117567595591639369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6908117567595591639368 rfl
  have hInt12 : (1 : Int) * 6908117567595591639369 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6535887016804408360631 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6908117567595591639369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6908117567595591639368 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1680500573050000000000 : Int) * 8 < (3 : Int) * 6908117567595591639369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7280348118386774918106 rfl
  have hBridge25 : q11EdgeS003G023082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082P06AtanIndex]
theorem q11EdgeS003G023082P06AtanRatio_exact : (q11EdgeS003G023082P06AtanReduced - (q11EdgeS003G023082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082P06AtanReduced * ((q11EdgeS003G023082P06AtanIndex : Rat) / 4)) = q11EdgeS003G023082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G023082P06AtanReduced = N3.frac (1680500573050000000000) (6908117567595591639369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27632470270382366557476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (1 : Int) * 6908117567595591639369) * (27632470270382366557476 : Int) = (-186115275395591639369 : Int) * 6908117567595591639369 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082P06AtanReduced - ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-186115275395591639369) (27632470270382366557476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (1 : Int) * (6908117567595591639369 : Int) = (420125143262500000000 : Int) * 6908117567595591639369 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082P06AtanReduced * ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (420125143262500000000) (6908117567595591639369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6908117567595591639369 + (420125143262500000000 : Int) * 1) * (6908117567595591639369 : Int) = (7328242710858091639369 : Int) * 1 * 6908117567595591639369 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082P06AtanReduced * ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7328242710858091639369) (6908117567595591639369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27632470270382366557476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6908117567595591639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29312970843432366557476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7328242710858091639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-186115275395591639369 : Int) * 6908117567595591639369 * (29312970843432366557476 : Int) = (-186115275395591639369 : Int) * 27632470270382366557476 * (7328242710858091639369 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082P06AtanReduced - ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P06AtanReduced * ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-186115275395591639369) (29312970843432366557476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082P06AtanRatio = N3.frac (-186115275395591639369) (29312970843432366557476) := rfl
  have hInt35 : (29312970843432366557476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29312970843432366557476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-186115275395591639369 : Int) * 29312970843432366557476 = (-186115275395591639369 : Int) * 29312970843432366557476 := rfl
  have hBridge38 : ((q11EdgeS003G023082P06AtanReduced - ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082P06AtanReduced * ((q11EdgeS003G023082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082P06AtanDown_exact : rdn q11EdgeS003G023082P06AtanRatio = q11EdgeS003G023082P06AtanDown := by
  have hBridge1 : q11EdgeS003G023082P06AtanRatio = N3.frac (-186115275395591639369) (29312970843432366557476) := rfl
  have hInt2 : 0 < (29312970843432366557476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6981070275 : Int) * 29312970843432366557476 ≤ (-186115275395591639369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22841887410114227112556 rfl
  have hInt4 : (-186115275395591639369 : Int) * 1099511627776 < ((-6981070275 : Int)+1) * 29312970843432366557476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6471083433318139444919 rfl
  have hBridge5 : (rdn q11EdgeS003G023082P06AtanRatio) = N3.frac (-6981070275) 1099511627776 := root129_rdn_cert (-6981070275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6981070275 : Int) * 1099511627776 = (-6981070275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082P06AtanRatio) = q11EdgeS003G023082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082P06AtanUp_exact : rup q11EdgeS003G023082P06AtanRatio = q11EdgeS003G023082P06AtanUp := by
  have hBridge1 : q11EdgeS003G023082P06AtanRatio = N3.frac (-186115275395591639369) (29312970843432366557476) := rfl
  have hInt2 : 0 < (29312970843432366557476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6981070274 : Int)-1) * 29312970843432366557476 < (-186115275395591639369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22841887410114227112555 rfl
  have hInt4 : (-186115275395591639369 : Int) * 1099511627776 ≤ (-6981070274 : Int) * 29312970843432366557476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6471083433318139444920 rfl
  have hBridge5 : (rup q11EdgeS003G023082P06AtanRatio) = N3.frac (-6981070274) 1099511627776 := root129_rup_cert (-6981070274 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082P06AtanUp = N3.frac (-3490535137) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6981070274 : Int) * 549755813888 = (-3490535137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082P06AtanRatio) = q11EdgeS003G023082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082P06AtanH0 : Rat := ((198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G023082P06AtanH1 : Rat := ((164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G023082P06AtanH2 : Rat := ((136043306637730037016457446000015644516644450343645495315994587046756625877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G023082P06AtanH3 : Rat := ((16076013956061524607971345066701705759872883277111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G023082P06AtanH4 : Rat := ((13297745397681260524587311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G023082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082P06AtanP1 : Rat := ((48735342184488575625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G023082P06AtanP2 : Rat := ((2375133577839191690390512036141344140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G023082P06AtanP3 : Rat := ((115752947649861638729402257897946332595190570426845947265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G023082P06AtanP4 : Rat := ((5641259512579199652476029451744372983923385518106641284784256291089019775390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G023082P06AtanP5 : Rat := ((274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G023082P06AtanP6 : Rat := ((13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G023082P06AtanH6_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 6 0 = q11EdgeS003G023082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082P06AtanH5_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 5 1 = q11EdgeS003G023082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48735342184488575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH6)) = q11EdgeS003G023082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P06AtanDown ^ 2) 5 0 q11EdgeS003G023082P06AtanH6 q11EdgeS003G023082P06AtanH5 q11EdgeS003G023082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1771f9ea3b1a392 : q11EdgeS003G023082P06AtanH4 = N3.frac (13297745397681260524587311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanH4_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 4 2 = q11EdgeS003G023082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH4 = N3.frac (13297745397681260524587311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1771f9ea3b1a392
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48735342184488575625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-48735342184488575625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH5) = N3.frac (-48735342184488575625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-48735342184488575625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297745397681260524587311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH5)) = N3.frac (13297745397681260524587311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297745397681260524587311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297745397681260524587311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH5)) = q11EdgeS003G023082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P06AtanDown ^ 2) 4 1 q11EdgeS003G023082P06AtanH5 q11EdgeS003G023082P06AtanH4 q11EdgeS003G023082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0a27bd4bbf130cd : q11EdgeS003G023082P06AtanH3 = N3.frac (16076013956061524607971345066701705759872883277111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanH3_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 3 3 = q11EdgeS003G023082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH3 = N3.frac (16076013956061524607971345066701705759872883277111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0a27bd4bbf130cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P06AtanH4 = N3.frac (13297745397681260524587311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1771f9ea3b1a392
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48735342184488575625 : Int) * (13297745397681260524587311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-72007796915356038455441882486779477482099375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH4) = N3.frac (-72007796915356038455441882486779477482099375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-72007796915356038455441882486779477482099375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076013956061524607971345066701705759872883277111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH4)) = N3.frac (16076013956061524607971345066701705759872883277111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076013956061524607971345066701705759872883277111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076013956061524607971345066701705759872883277111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH4)) = q11EdgeS003G023082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P06AtanDown ^ 2) 3 2 q11EdgeS003G023082P06AtanH4 q11EdgeS003G023082P06AtanH3 q11EdgeS003G023082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c68959204005dc9d : q11EdgeS003G023082P06AtanH2 = N3.frac (136043306637730037016457446000015644516644450343645495315994587046756625877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanH2_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 2 4 = q11EdgeS003G023082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH2 = N3.frac (136043306637730037016457446000015644516644450343645495315994587046756625877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c68959204005dc9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P06AtanH3 = N3.frac (16076013956061524607971345066701705759872883277111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0a27bd4bbf130cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-48735342184488575625 : Int) * (16076013956061524607971345066701705759872883277111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-783470041111272291292311437816240414361943155432891873818090555019375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH3) = N3.frac (-783470041111272291292311437816240414361943155432891873818090555019375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-783470041111272291292311437816240414361943155432891873818090555019375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043306637730037016457446000015644516644450343645495315994587046756625877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH3)) = N3.frac (136043306637730037016457446000015644516644450343645495315994587046756625877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043306637730037016457446000015644516644450343645495315994587046756625877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043306637730037016457446000015644516644450343645495315994587046756625877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH3)) = q11EdgeS003G023082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P06AtanDown ^ 2) 2 3 q11EdgeS003G023082P06AtanH3 q11EdgeS003G023082P06AtanH2 q11EdgeS003G023082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0959687f6d60d1fb : q11EdgeS003G023082P06AtanH1 = N3.frac (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanH1_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 1 5 = q11EdgeS003G023082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH1 = N3.frac (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0959687f6d60d1fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P06AtanH2 = N3.frac (136043306637730037016457446000015644516644450343645495315994587046756625877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c68959204005dc9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-48735342184488575625 : Int) * (136043306637730037016457446000015644516644450343645495315994587046756625877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-1326023420179815864515927134340410667367466392898331397888918694133580959469570023615749289625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH2) = N3.frac (-1326023420179815864515927134340410667367466392898331397888918694133580959469570023615749289625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-1326023420179815864515927134340410667367466392898331397888918694133580959469570023615749289625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH2)) = N3.frac (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH2)) = q11EdgeS003G023082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P06AtanDown ^ 2) 1 4 q11EdgeS003G023082P06AtanH2 q11EdgeS003G023082P06AtanH1 q11EdgeS003G023082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b9bfea966ea0ddca : q11EdgeS003G023082P06AtanH0 = N3.frac (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanH0_exact : hsum (-q11EdgeS003G023082P06AtanDown ^ 2) 0 6 = q11EdgeS003G023082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge8 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (-48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082P06AtanH0 = N3.frac (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9bfea966ea0ddca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082P06AtanH1 = N3.frac (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0959687f6d60d1fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-48735342184488575625 : Int) * (164467023695649536896823123593652491592406145822283568291728537046228518142230913641697233446247477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-2671785559290623677233933404376901288754772528222052943642295307697009636879524103205077516685271204744480344326649375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH1) = N3.frac (-2671785559290623677233933404376901288754772528222052943642295307697009636879524103205077516685271204744480344326649375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-2671785559290623677233933404376901288754772528222052943642295307697009636879524103205077516685271204744480344326649375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH1)) = N3.frac (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082P06AtanDown ^ 2)) * q11EdgeS003G023082P06AtanH1)) = q11EdgeS003G023082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082P06AtanDown ^ 2) 0 5 q11EdgeS003G023082P06AtanH1 q11EdgeS003G023082P06AtanH0 q11EdgeS003G023082P06AtanH1_exact hBridge33
theorem q11EdgeS003G023082P06AtanP0_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b5b01b0ac541f80e : q11EdgeS003G023082P06AtanP1 = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanP1_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP1 = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5b01b0ac541f80e
  have hBridge2 : q11EdgeS003G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge10 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48735342184488575625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06AtanP0 * (q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48735342184488575625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (48735342184488575625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P06AtanP0 * (q11EdgeS003G023082P06AtanDown ^ 2)) = q11EdgeS003G023082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06AtanDown ^ 2) 0 q11EdgeS003G023082P06AtanP0 q11EdgeS003G023082P06AtanP1 q11EdgeS003G023082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1f5b5a6538525f44 : q11EdgeS003G023082P06AtanP2 = N3.frac (2375133577839191690390512036141344140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanP2_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP2 = N3.frac (2375133577839191690390512036141344140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f5b5a6538525f44
  have hBridge2 : q11EdgeS003G023082P06AtanP1 = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5b01b0ac541f80e
  have hBridge3 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge10 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48735342184488575625 : Int) * (48735342184488575625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2375133577839191690390512036141344140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06AtanP1 * (q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (2375133577839191690390512036141344140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2375133577839191690390512036141344140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2375133577839191690390512036141344140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P06AtanP1 * (q11EdgeS003G023082P06AtanDown ^ 2)) = q11EdgeS003G023082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06AtanDown ^ 2) 1 q11EdgeS003G023082P06AtanP1 q11EdgeS003G023082P06AtanP2 q11EdgeS003G023082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58c3d99744aaa77f : q11EdgeS003G023082P06AtanP3 = N3.frac (115752947649861638729402257897946332595190570426845947265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanP3_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP3 = N3.frac (115752947649861638729402257897946332595190570426845947265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58c3d99744aaa77f
  have hBridge2 : q11EdgeS003G023082P06AtanP2 = N3.frac (2375133577839191690390512036141344140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f5b5a6538525f44
  have hBridge3 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge10 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2375133577839191690390512036141344140625 : Int) * (48735342184488575625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (115752947649861638729402257897946332595190570426845947265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06AtanP2 * (q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (115752947649861638729402257897946332595190570426845947265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115752947649861638729402257897946332595190570426845947265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (115752947649861638729402257897946332595190570426845947265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P06AtanP2 * (q11EdgeS003G023082P06AtanDown ^ 2)) = q11EdgeS003G023082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06AtanDown ^ 2) 2 q11EdgeS003G023082P06AtanP2 q11EdgeS003G023082P06AtanP3 q11EdgeS003G023082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6de78ca778df798e : q11EdgeS003G023082P06AtanP4 = N3.frac (5641259512579199652476029451744372983923385518106641284784256291089019775390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanP4_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP4 = N3.frac (5641259512579199652476029451744372983923385518106641284784256291089019775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6de78ca778df798e
  have hBridge2 : q11EdgeS003G023082P06AtanP3 = N3.frac (115752947649861638729402257897946332595190570426845947265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58c3d99744aaa77f
  have hBridge3 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge10 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115752947649861638729402257897946332595190570426845947265625 : Int) * (48735342184488575625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5641259512579199652476029451744372983923385518106641284784256291089019775390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06AtanP3 * (q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (5641259512579199652476029451744372983923385518106641284784256291089019775390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5641259512579199652476029451744372983923385518106641284784256291089019775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5641259512579199652476029451744372983923385518106641284784256291089019775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P06AtanP3 * (q11EdgeS003G023082P06AtanDown ^ 2)) = q11EdgeS003G023082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06AtanDown ^ 2) 3 q11EdgeS003G023082P06AtanP3 q11EdgeS003G023082P06AtanP4 q11EdgeS003G023082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c463fadffc881815 : q11EdgeS003G023082P06AtanP5 = N3.frac (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanP5_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP5 = N3.frac (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c463fadffc881815
  have hBridge2 : q11EdgeS003G023082P06AtanP4 = N3.frac (5641259512579199652476029451744372983923385518106641284784256291089019775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6de78ca778df798e
  have hBridge3 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge10 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5641259512579199652476029451744372983923385518106641284784256291089019775390625 : Int) * (48735342184488575625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06AtanP4 * (q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P06AtanP4 * (q11EdgeS003G023082P06AtanDown ^ 2)) = q11EdgeS003G023082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06AtanDown ^ 2) 4 q11EdgeS003G023082P06AtanP4 q11EdgeS003G023082P06AtanP5 q11EdgeS003G023082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9799efccaadbce22 : q11EdgeS003G023082P06AtanP6 = N3.frac (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanP6_exact : (q11EdgeS003G023082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G023082P06AtanP6 = N3.frac (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9799efccaadbce22
  have hBridge2 : q11EdgeS003G023082P06AtanP5 = N3.frac (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c463fadffc881815
  have hBridge3 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6981070275 : Int) * (-6981070275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48735342184488575625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082P06AtanDown ^ 2) = (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanDown) := pow_two q11EdgeS003G023082P06AtanDown
  have hBridge10 : (q11EdgeS003G023082P06AtanDown ^ 2) = N3.frac (48735342184488575625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274928712697048529356418756020632191954935738435530773848527024044542359766383931408023834228515625 : Int) * (48735342184488575625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082P06AtanP5 * (q11EdgeS003G023082P06AtanDown ^ 2)) = N3.frac (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082P06AtanP5 * (q11EdgeS003G023082P06AtanDown ^ 2)) = q11EdgeS003G023082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082P06AtanDown ^ 2) 5 q11EdgeS003G023082P06AtanP5 q11EdgeS003G023082P06AtanP6 q11EdgeS003G023082P06AtanP5_exact hBridge19
def q11EdgeS003G023082P06AtanSeries : QI := ⟨((-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775 : Rat) / (1001 * 2 ^ 520)), ((-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G023082P06AtanShifted : QI := ⟨((390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461 : Rat) / (477313995361328125 * 2 ^ 520)), ((390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G023082P06AtanPositive : QI := ⟨((2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G023082P06AtanValue : QI := ⟨((366183228495 : Rat) / 274877906944), ((732366456991 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_eacc69e1770ba90a : q11EdgeS003G023082P06AtanSeries.lo = N3.frac (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae3fac63b32bfa88 : q11EdgeS003G023082P06AtanSeries.hi = N3.frac (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanSeries_exact : atser q11EdgeS003G023082P06AtanRatio = q11EdgeS003G023082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082P06AtanRatio q11EdgeS003G023082P06AtanDown q11EdgeS003G023082P06AtanUp q11EdgeS003G023082P06AtanH0 q11EdgeS003G023082P06AtanP6 q11EdgeS003G023082P06AtanSeries
    q11EdgeS003G023082P06AtanDown_exact q11EdgeS003G023082P06AtanUp_exact q11EdgeS003G023082P06AtanH0_exact q11EdgeS003G023082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P06AtanDown = N3.frac (-6981070275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082P06AtanUp = N3.frac (-3490535137) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082P06AtanH0 = N3.frac (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9bfea966ea0ddca
  have hBridge7 : q11EdgeS003G023082P06AtanP6 = N3.frac (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9799efccaadbce22
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6981070275 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6981070274 rfl
  have hBridge11 : q11EdgeS003G023082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-6981070275 : Int) * (198830568827132670779828542310827537422098591275321988435017128158322169885659892462379487125053927749359799761557230340577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-1388050173800437501462422106322697932148862603671524674517591842501928394062280424028813993338459182783053348395359268441930221048675 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanH0) = N3.frac (-1388050173800437501462422106322697932148862603671524674517591842501928394062280424028813993338459182783053348395359268441930221048675) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082P06AtanDown) = N3.frac (6981070275) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6981070275) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6981070275 : Int) * (13398744889631609072675443292346763180414268006465815787411259071221745306999507508751062367632033009588718414306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) = N3.frac (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) / (13 : Rat)) = N3.frac (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1388050173800437501462422106322697932148862603671524674517591842501928394062280424028813993338459182783053348395359268441930221048675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanH0) - (((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) / (13 : Rat))) = N3.frac (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1388050173800437501462422106322697932148862603671524674517591842501928394062280424028813993338459182783053348395359268441930221048675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (93537579671315381797674851890650123431254508565822014397122459902430234096315011308981343869347107781058592097461223602294921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-21814646022362990963237492251376161727828863802341064294853045509536335253072999803432426855325337316631694686676370117846822065723992281853640365331639534025 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanH0) + (((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) / (13 : Rat))) = N3.frac (-21814646022362990963237492251376161727828863802341064294853045509536335253072999803432426855325337316631694686676370117846822065723992281853640365331639534025) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-3490535137 : Int) * 1099511627776 - (-6981070275 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G023082P06AtanUp - q11EdgeS003G023082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-21814646022362990963237492251376161727828863802341064294853045509536335253072999803432426855325337316631694686676370117846822065723992281853640365331639534025 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanH0) + (((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P06AtanUp - q11EdgeS003G023082P06AtanDown)) = N3.frac (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082P06AtanSeries.lo = N3.frac (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eacc69e1770ba90a
  have hBridge53 : q11EdgeS003G023082P06AtanSeries.hi = N3.frac (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae3fac63b32bfa88
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanH0) - (((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) / (13 : Rat))) = q11EdgeS003G023082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082P06AtanDown * q11EdgeS003G023082P06AtanH0) + (((-q11EdgeS003G023082P06AtanDown) * q11EdgeS003G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G023082P06AtanUp - q11EdgeS003G023082P06AtanDown)) = q11EdgeS003G023082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3146bb854fdff699 : q11EdgeS003G023082P06AtanShifted.lo = N3.frac (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e91a43e8b703b096 : q11EdgeS003G023082P06AtanShifted.hi = N3.frac (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanShifted_exact : atanS q11EdgeS003G023082P06AtanReduced = q11EdgeS003G023082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082P06AtanReduced q11EdgeS003G023082P06AtanRatio q11EdgeS003G023082P06AtanIndex q11EdgeS003G023082P06AtanSeries q11EdgeS003G023082P06AtanShifted
    q11EdgeS003G023082P06AtanIndex_exact q11EdgeS003G023082P06AtanRatio_exact q11EdgeS003G023082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082P06AtanSeries.lo = N3.frac (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eacc69e1770ba90a
  have hBridge9 : q11EdgeS003G023082P06AtanSeries.hi = N3.frac (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae3fac63b32bfa88
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-21814646022362990963237492265780948997211432599182991486013164517949529572209590020589285680299593367464206428259497073726276664007015464862668800085057502775 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082P06AtanSeries.lo) = N3.frac (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-21814646019238120664371184027763182900805904330286717554045409387526319136488002692873841469584910907465139223545383359794294036205648858198672791740043067849 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082P06AtanSeries.hi) = N3.frac (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082P06AtanShifted.lo = N3.frac (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3146bb854fdff699
  have hBridge21 : q11EdgeS003G023082P06AtanShifted.hi = N3.frac (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e91a43e8b703b096
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082P06AtanSeries.lo) = q11EdgeS003G023082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082P06AtanSeries.hi) = q11EdgeS003G023082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_913a367a0d645aed : q11EdgeS003G023082P06AtanPositive.lo = N3.frac (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9620f235143f3793 : q11EdgeS003G023082P06AtanPositive.hi = N3.frac (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082P06AtanPositive_exact : atanP q11EdgeS003G023082P06AtanMagnitude = q11EdgeS003G023082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082P06AtanMagnitude q11EdgeS003G023082P06AtanReduced q11EdgeS003G023082P06AtanShifted q11EdgeS003G023082P06AtanPositive
    q11EdgeS003G023082P06AtanReduced_exact q11EdgeS003G023082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P06AtanMagnitude = N3.frac (6908117567595591639369) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (6908117567595591639369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5227616994545591639368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082P06AtanShifted.lo = N3.frac (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3146bb854fdff699
  have hBridge24 : q11EdgeS003G023082P06AtanShifted.hi = N3.frac (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e91a43e8b703b096
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (390954349119701600711950798990956952747272681966116249534640350906741432388051825564256578083512316001358642609091141872167295992108546458048006454220276786242719637643111587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P06AtanShifted.hi) = N3.frac (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (390954349118211546435609374670827316735623354226030290795142946872190451271506412904439753677224294833520665483438719099061552471608249414457863670896640351982166944123802461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P06AtanShifted.lo) = N3.frac (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082P06AtanPositive.lo = N3.frac (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_913a367a0d645aed
  have hBridge46 : q11EdgeS003G023082P06AtanPositive.hi = N3.frac (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9620f235143f3793
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082P06AtanShifted.hi) = q11EdgeS003G023082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082P06AtanShifted.lo) = q11EdgeS003G023082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082P06AtanValue_exact : atanI q11EdgeS003G023082P06AtanArgument = q11EdgeS003G023082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082P06AtanArgument q11EdgeS003G023082P06AtanMagnitude q11EdgeS003G023082P06AtanPositive q11EdgeS003G023082P06AtanValue
    q11EdgeS003G023082P06AtanMagnitude_exact q11EdgeS003G023082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P06AtanArgument = N3.frac (6908117567595591639369) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (6908117567595591639369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6908117567595591639369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082P06AtanPositive.lo = N3.frac (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_913a367a0d645aed
  have hBridge10 : q11EdgeS003G023082P06AtanPositive.hi = N3.frac (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9620f235143f3793
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1464732913980 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1552695357339740774823201990705861625623452033465756945388807710067683977674554027993632264118894528790077122504640919836844856579263448072890605061203332630328577462766665728 rfl
  have hInt13 : (2182531537375909169285045715216309542467108741804097812452891018723549362521359469170032971660919611941605449168448090840080394614528353031630190432292494785255604777039778653 : Int) * 1099511627776 < ((1464732913980 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85636641912278231118399452556351750060977310578796981747579619664430987425985586725444417090220501863941662901202895703268380321952191150300322997279355369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G023082P06AtanPositive.lo) = N3.frac (1464732913980) 1099511627776 := root129_rdn_cert (1464732913980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1464732913982 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1552695369949296365721129920337287184324382310704700503248356472513966308363747598727781223427977679773196882368566740585086880004029076173230028229556398979257458715938258943 rfl
  have hInt17 : (2182531537377399223569578799532699273508466076760494838070810569478323113273586818478510370892710331183038809700146088766456232062057869152920899400122209415632112110851501219 : Int) * 1099511627776 ≤ (1464732913982 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85636629302722640220471522924926191360047033339853423888030857218148656736792015991295457781137350880821903037277074955026356897186563049960899828926289020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G023082P06AtanPositive.hi) = N3.frac (1464732913982) 1099511627776 := root129_rup_cert (1464732913982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082P06AtanValue.lo = N3.frac (366183228495) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G023082P06AtanValue.hi = N3.frac (732366456991) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464732913980 : Int) * 274877906944 = (366183228495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082P06AtanPositive.lo) = q11EdgeS003G023082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1464732913982 : Int) * 549755813888 = (732366456991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082P06AtanPositive.hi) = q11EdgeS003G023082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082P06 : EV := ⟨⟨((-256697581191 : Rat) / 549755813888), ((-513395162379 : Rat) / 1099511627776)⟩, ⟨((363601222003 : Rat) / 1099511627776), ((90900305501 : Rat) / 274877906944)⟩, ⟨((366183228495 : Rat) / 274877906944), ((732366456991 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G023082P06AtU_exact : edge q11EdgeS003G023082P06U q11EdgeS003G023082Y = q11EdgeS003G023082P06 := by
  refine q11Edge082_exact q11EdgeS003G023082P06U q11EdgeS003G023082Y q11EdgeS003G023082P06LogArgument q11EdgeS003G023082P06AtanArgument q11EdgeS003G023082P06LogValue q11EdgeS003G023082P06AtanValue q11EdgeS003G023082P06
    q11EdgeS003G023082P06LogArgument_exact q11EdgeS003G023082P06AtanArgument_exact q11EdgeS003G023082P06LogValue_exact q11EdgeS003G023082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082P06U = N3.frac (6908117567595591639369) (5107705122938974405000) := rfl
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
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (6908117567595591639369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6908117567595591639369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082P06LogValue.lo = N3.frac (363601222003) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G023082P06LogValue.hi = N3.frac (90900305501) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (363601222003 : Int) * (1099511627776 : Int) = (363601222003 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) = N3.frac (363601222003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (90900305501 : Int) * (274877906944 : Int) = (90900305501 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) = N3.frac (90900305501) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082P06AtanValue.lo = N3.frac (366183228495) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G023082P06AtanValue.hi = N3.frac (732366456991) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((363601222003 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-735910405773 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) - (1 : Rat)) = N3.frac (-735910405773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6908117567595591639369 : Int) * (-735910405773 : Int) * (5615981173922445945153551073280000 : Int) = (-5083755602296861599294047071677237 : Int) * 5107705122938974405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5083755602296861599294047071677237) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (366183228495 : Int) * (2193742646063455447325605888 : Int) = (961517383323666545405859375 : Int) * 1021541024587794881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.lo) = N3.frac (961517383323666545405859375) (2193742646063455447325605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2193742646063455447325605888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5083755602296861599294047071677237 : Int) * 2193742646063455447325605888 + (961517383323666545405859375 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (-2622271100988275243055047071677237 : Int) * 5615981173922445945153551073280000 * 2193742646063455447325605888 := rfl
  have hBridge57 : ((q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.lo)) = N3.frac (-2622271100988275243055047071677237) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((90900305501 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-183977601443 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) - (1 : Rat)) = N3.frac (-183977601443) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6908117567595591639369 : Int) * (-183977601443 : Int) * (1403995293480611486288387768320000 : Int) = (-1270938900572488370431612870009467 : Int) * 5107705122938974405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1270938900572488370431612870009467) (1403995293480611486288387768320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (732366456991 : Int) * (4387485292126910894651211776 : Int) = (1923034766649958872957109375 : Int) * 1021541024587794881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.hi) = N3.frac (1923034766649958872957109375) (4387485292126910894651211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4387485292126910894651211776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1403995293480611486288387768320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1270938900572488370431612870009467 : Int) * 4387485292126910894651211776 + (1923034766649958872957109375 : Int) * 1403995293480611486288387768320000) * (1403995293480611486288387768320000 : Int) = (-655567775244501531085337870009467 : Int) * 1403995293480611486288387768320000 * 4387485292126910894651211776 := rfl
  have hBridge77 : ((q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.hi)) = N3.frac (-655567775244501531085337870009467) (1403995293480611486288387768320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-513395162382 : Int) * 5615981173922445945153551073280000 ≤ (-2622271100988275243055047071677237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2586925104547974238374980996825088 rfl
  have hInt80 : (-2622271100988275243055047071677237 : Int) * 1099511627776 < ((-513395162382 : Int)+1) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3029056069374471706778570076454911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.lo))) = N3.frac (-513395162382) 1099511627776 := root129_rdn_cert (-513395162382 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1403995293480611486288387768320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-513395162379 : Int)-1) * 1403995293480611486288387768320000 < (-655567775244501531085337870009467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661494547355876404006466101444607 rfl
  have hInt84 : (-655567775244501531085337870009467 : Int) * 1099511627776 ≤ (-513395162379 : Int) * 1403995293480611486288387768320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742500746124735082281921666875392 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.hi))) = N3.frac (-513395162379) 1099511627776 := root129_rup_cert (-513395162379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082P06.g.lo = N3.frac (-256697581191) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-513395162382 : Int) * 549755813888 = (-256697581191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.lo))) = q11EdgeS003G023082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082P06.g.hi = N3.frac (-513395162379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-513395162379 : Int) * 1099511627776 = (-513395162379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082P06AtanValue.hi))) = q11EdgeS003G023082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082P06.l.lo = N3.frac (363601222003) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (363601222003 : Int) * 1099511627776 = (363601222003 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.lo) = q11EdgeS003G023082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082P06.l.hi = N3.frac (90900305501) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (90900305501 : Int) * 274877906944 = (90900305501 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082P06LogValue.hi) = q11EdgeS003G023082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082P06.a.lo = N3.frac (366183228495) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (366183228495 : Int) * 274877906944 = (366183228495 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G023082P06AtanValue.lo = q11EdgeS003G023082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082P06.a.hi = N3.frac (732366456991) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (732366456991 : Int) * 549755813888 = (732366456991 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G023082P06AtanValue.hi = q11EdgeS003G023082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082P06_exact : edge (q11EdgeS003G023082X - pinnedEdge 6) q11EdgeS003G023082Y = q11EdgeS003G023082P06 := by
  rw [q11EdgeS003G023082P06U_exact]
  exact q11EdgeS003G023082P06AtU_exact

end Li2Lean.P0.Q11Data
end
