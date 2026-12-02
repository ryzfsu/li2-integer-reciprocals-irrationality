/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082P05U : Rat := ((3159057746590047174637 : Rat) / 3152986981476739002500)
def q11EdgeS004G030082P05LogArgument : Rat := ((18540468420196004218958639844701106376081769 : Rat) / 9941326905361798097662132981504695006250000)
def q11EdgeS004G030082P05AtanArgument : Rat := ((3159057746590047174637 : Rat) / 2925888339275000000000)
theorem q11EdgeS004G030082P05U_exact : q11EdgeS004G030082X - pinnedEdge 5 = q11EdgeS004G030082P05U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (28 : Int) * 6305973962953478005000) * (3152986981476739002500 : Int) = (3159057746590047174637 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 5) = N3.frac (3159057746590047174637) (3152986981476739002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P05U = N3.frac (3159057746590047174637) (3152986981476739002500) := rfl
  have hInt9 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3159057746590047174637 : Int) * 3152986981476739002500 = (3159057746590047174637 : Int) * 3152986981476739002500 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 5) = q11EdgeS004G030082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P05LogArgument_exact : q11EdgeS004G030082P05U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P05LogArgument := by
  have hBridge1 : q11EdgeS004G030082P05U = N3.frac (3159057746590047174637) (3152986981476739002500) := rfl
  have hInt2 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3159057746590047174637 : Int) * (3159057746590047174637 : Int) * (9941326905361798097662132981504695006250000 : Int) = (9979645846290586711433014844701106376081769 : Int) * 3152986981476739002500 * 3152986981476739002500 := rfl
  have hBridge6 : (q11EdgeS004G030082P05U * q11EdgeS004G030082P05U) = N3.frac (9979645846290586711433014844701106376081769) (9941326905361798097662132981504695006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05U ^ 2) = (q11EdgeS004G030082P05U * q11EdgeS004G030082P05U) := pow_two q11EdgeS004G030082P05U
  have hBridge8 : (q11EdgeS004G030082P05U ^ 2) = N3.frac (9979645846290586711433014844701106376081769) (9941326905361798097662132981504695006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9979645846290586711433014844701106376081769 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 9941326905361798097662132981504695006250000) * (9941326905361798097662132981504695006250000 : Int) = (18540468420196004218958639844701106376081769 : Int) * 9941326905361798097662132981504695006250000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P05U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (18540468420196004218958639844701106376081769) (9941326905361798097662132981504695006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P05LogArgument = N3.frac (18540468420196004218958639844701106376081769) (9941326905361798097662132981504695006250000) := rfl
  have hInt23 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18540468420196004218958639844701106376081769 : Int) * 9941326905361798097662132981504695006250000 = (18540468420196004218958639844701106376081769 : Int) * 9941326905361798097662132981504695006250000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P05U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P05AtanArgument_exact : q11EdgeS004G030082P05U / q11EdgeS004G030082Y = q11EdgeS004G030082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P05U = N3.frac (3159057746590047174637) (3152986981476739002500) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3159057746590047174637 : Int) * 1261194792590695601 * (2925888339275000000000 : Int) = (3159057746590047174637 : Int) * 3152986981476739002500 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P05U / q11EdgeS004G030082Y) = N3.frac (3159057746590047174637) (2925888339275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P05AtanArgument = N3.frac (3159057746590047174637) (2925888339275000000000) := rfl
  have hInt10 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3159057746590047174637 : Int) * 2925888339275000000000 = (3159057746590047174637 : Int) * 2925888339275000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P05U / q11EdgeS004G030082Y) = q11EdgeS004G030082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P05LogK : Int := 1
def q11EdgeS004G030082P05LogDown : Rat := ((256322179203 : Rat) / 274877906944)
def q11EdgeS004G030082P05LogUp : Rat := ((1025288716813 : Rat) / 1099511627776)
def q11EdgeS004G030082P05LogY : Rat := ((-18555727741 : Rat) / 531200086147)
theorem q11EdgeS004G030082P05LogK_exact : logRed q11EdgeS004G030082P05LogArgument = q11EdgeS004G030082P05LogK := by
  have hBridge1 : q11EdgeS004G030082P05LogArgument = N3.frac (18540468420196004218958639844701106376081769) (9941326905361798097662132981504695006250000) := rfl
  have hInt2 : (9941326905361798097662132981504695006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2207944351855627809213459349098072800757671 : Int) * 18540468420196004218958639844701106376081769 + (4117792616501790076580124890273845458850472 : Int) * 9941326905361798097662132981504695006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P05LogArgument.num = (18540468420196004218958639844701106376081769 : Int) ∧ q11EdgeS004G030082P05LogArgument.den = (9941326905361798097662132981504695006250000 : Nat) := N3.canonical hInt2 (-2207944351855627809213459349098072800757671) (4117792616501790076580124890273845458850472) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 18540468420196004218958639844701106376081769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18540468420196004218958639844701106376081769 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18540468420196004218958639844701106376081769 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9941326905361798097662132981504695006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9941326905361798097662132981504695006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9941326905361798097662132981504695006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19882653810723596195324265963009390012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18540468420196004218958639844701106376081769 : Int) * 1 * (19882653810723596195324265963009390012500000 : Int) = (18540468420196004218958639844701106376081769 : Int) * 9941326905361798097662132981504695006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P05LogArgument / pow2z (1 : Int)) = N3.frac (18540468420196004218958639844701106376081769) (19882653810723596195324265963009390012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (19882653810723596195324265963009390012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19882653810723596195324265963009390012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (18540468420196004218958639844701106376081769 : Int) * 3 ≤ (4 : Int) * 19882653810723596195324265963009390012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23909209982306372124421144317934240921754693 rfl
  have hBridge42 : (q11EdgeS004G030082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (19882653810723596195324265963009390012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19882653810723596195324265963009390012499999 rfl
  have hInt45 : (2 : Int) * 19882653810723596195324265963009390012500000 ≤ (18540468420196004218958639844701106376081769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15856097639140820266227387608084539103245307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18540468420196004218958639844701106376081769 : Int) - (Nat.log2 9941326905361798097662132981504695006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G030082P05LogDown_exact : rdn (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK) = q11EdgeS004G030082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogArgument = N3.frac (18540468420196004218958639844701106376081769) (9941326905361798097662132981504695006250000) := rfl
  have hInt10 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19882653810723596195324265963009390012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18540468420196004218958639844701106376081769 : Int) * 1 * (19882653810723596195324265963009390012500000 : Int) = (18540468420196004218958639844701106376081769 : Int) * 9941326905361798097662132981504695006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK) = N3.frac (18540468420196004218958639844701106376081769) (19882653810723596195324265963009390012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (19882653810723596195324265963009390012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1025288716812 : Int) * 19882653810723596195324265963009390012500000 ≤ (18540468420196004218958639844701106376081769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5213883444115651806540375930824625917615744 rfl
  have hInt18 : (18540468420196004218958639844701106376081769 : Int) * 1099511627776 < ((1025288716812 : Int)+1) * 19882653810723596195324265963009390012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14668770366607944388783890032184764094884255 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK)) = N3.frac (1025288716812) 1099511627776 := root129_rdn_cert (1025288716812 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P05LogDown = N3.frac (256322179203) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025288716812 : Int) * 274877906944 = (256322179203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK)) = q11EdgeS004G030082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P05LogUp_exact : rup (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK) = q11EdgeS004G030082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogArgument = N3.frac (18540468420196004218958639844701106376081769) (9941326905361798097662132981504695006250000) := rfl
  have hInt10 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19882653810723596195324265963009390012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18540468420196004218958639844701106376081769 : Int) * 1 * (19882653810723596195324265963009390012500000 : Int) = (18540468420196004218958639844701106376081769 : Int) * 9941326905361798097662132981504695006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK) = N3.frac (18540468420196004218958639844701106376081769) (19882653810723596195324265963009390012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (19882653810723596195324265963009390012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1025288716813 : Int)-1) * 19882653810723596195324265963009390012500000 < (18540468420196004218958639844701106376081769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5213883444115651806540375930824625917615743 rfl
  have hInt18 : (18540468420196004218958639844701106376081769 : Int) * 1099511627776 ≤ (1025288716813 : Int) * 19882653810723596195324265963009390012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14668770366607944388783890032184764094884256 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK)) = N3.frac (1025288716813) 1099511627776 := root129_rup_cert (1025288716813 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P05LogUp = N3.frac (1025288716813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025288716813 : Int) * 1099511627776 = (1025288716813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P05LogArgument / pow2z q11EdgeS004G030082P05LogK)) = q11EdgeS004G030082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P05LogY_exact : logCoordinate q11EdgeS004G030082P05LogDown = q11EdgeS004G030082P05LogY := by
  have hBridge1 : q11EdgeS004G030082P05LogDown = N3.frac (256322179203) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((256322179203 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-18555727741 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P05LogDown - (1 : Rat)) = N3.frac (-18555727741) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((256322179203 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (531200086147 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P05LogDown + (1 : Rat)) = N3.frac (531200086147) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18555727741 : Int) * 274877906944 * (531200086147 : Int) = (-18555727741 : Int) * 274877906944 * (531200086147 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P05LogDown - (1 : Rat)) / (q11EdgeS004G030082P05LogDown + (1 : Rat))) = N3.frac (-18555727741) (531200086147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P05LogDown = ((q11EdgeS004G030082P05LogDown - (1 : Rat)) / (q11EdgeS004G030082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P05LogDown = N3.frac (-18555727741) (531200086147) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt23 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18555727741 : Int) * 531200086147 = (-18555727741 : Int) * 531200086147 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P05LogDown = q11EdgeS004G030082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P05LogH0 : Rat := ((6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532 : Rat) / 6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785)
def q11EdgeS004G030082P05LogH1 : Rat := ((7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787 : Rat) / 21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865)
def q11EdgeS004G030082P05LogH2 : Rat := ((15583348243489360948283175492747133802969350404094594940044634353436287072 : Rat) / 77848824588342082830567253030075420539067107218756955572110521872335997985)
def q11EdgeS004G030082P05LogH3 : Rat := ((7890056813446744033579414160069293877844967060895 : Rat) / 55177978011103729661570689362610054078514378590533)
def q11EdgeS004G030082P05LogH4 : Rat := ((3107007682036365487029428 : Rat) / 27935179620735441909255291)
def q11EdgeS004G030082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P05LogP1 : Rat := ((344315031998116963081 : Rat) / 282173531522580221305609)
def q11EdgeS004G030082P05LogP2 : Rat := ((118552841259864308165958213012038317012561 : Rat) / 79621901891924573826220330970577278612574860881)
def q11EdgeS004G030082P05LogP3 : Rat := ((40819525331857860204875092458695897013293150774574721850260441 : Rat) / 22467193243388768493670202894682661050235817379150636528747625359981529)
def q11EdgeS004G030082P05LogP4 : Rat := ((14054776170786585082677149938292715755517472777658667303585165303480915599831778721 : Rat) / 6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161)
def q11EdgeS004G030082P05LogP5 : Rat := ((4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401 : Rat) / 1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049)
def q11EdgeS004G030082P05LogP6 : Rat := ((1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481 : Rat) / 504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841)
theorem q11EdgeS004G030082P05LogH6_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 6 0 = q11EdgeS004G030082P05LogH6 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P05LogH5_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 5 1 = q11EdgeS004G030082P05LogH5 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344315031998116963081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 282173531522580221305609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH6)) = q11EdgeS004G030082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 5 0 q11EdgeS004G030082P05LogH6 q11EdgeS004G030082P05LogH5 q11EdgeS004G030082P05LogH6_exact hBridge32
theorem q11EdgeS004G030082P05LogH4_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 4 2 = q11EdgeS004G030082P05LogH4 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH4 = N3.frac (3107007682036365487029428) (27935179620735441909255291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3103908846748382434361699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344315031998116963081 : Int) * (1 : Int) * (3103908846748382434361699 : Int) = (344315031998116963081 : Int) * 282173531522580221305609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH5) = N3.frac (344315031998116963081) (3103908846748382434361699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3103908846748382434361699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27935179620735441909255291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3103908846748382434361699 + (344315031998116963081 : Int) * 9) * (27935179620735441909255291 : Int) = (3107007682036365487029428 : Int) * 9 * 3103908846748382434361699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH5)) = N3.frac (3107007682036365487029428) (27935179620735441909255291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27935179620735441909255291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27935179620735441909255291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3107007682036365487029428 : Int) * 27935179620735441909255291 = (3107007682036365487029428 : Int) * 27935179620735441909255291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH5)) = q11EdgeS004G030082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 4 1 q11EdgeS004G030082P05LogH5 q11EdgeS004G030082P05LogH4 q11EdgeS004G030082P05LogH5_exact hBridge32
theorem q11EdgeS004G030082P05LogH3_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 3 3 = q11EdgeS004G030082P05LogH3 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH3 = N3.frac (7890056813446744033579414160069293877844967060895) (55177978011103729661570689362610054078514378590533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P05LogH4 = N3.frac (3107007682036365487029428) (27935179620735441909255291) := rfl
  have hInt19 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27935179620735441909255291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7882568287300532808795812766087150582644911227219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344315031998116963081 : Int) * (3107007682036365487029428 : Int) * (7882568287300532808795812766087150582644911227219 : Int) = (1069789449458746397657341997449042171436547668 : Int) * 282173531522580221305609 * 27935179620735441909255291 := rfl
  have hBridge23 : ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH4) = N3.frac (1069789449458746397657341997449042171436547668) (7882568287300532808795812766087150582644911227219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7882568287300532808795812766087150582644911227219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55177978011103729661570689362610054078514378590533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7882568287300532808795812766087150582644911227219 + (1069789449458746397657341997449042171436547668 : Int) * 7) * (55177978011103729661570689362610054078514378590533 : Int) = (7890056813446744033579414160069293877844967060895 : Int) * 7 * 7882568287300532808795812766087150582644911227219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH4)) = N3.frac (7890056813446744033579414160069293877844967060895) (55177978011103729661570689362610054078514378590533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55177978011103729661570689362610054078514378590533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55177978011103729661570689362610054078514378590533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7890056813446744033579414160069293877844967060895 : Int) * 55177978011103729661570689362610054078514378590533 = (7890056813446744033579414160069293877844967060895 : Int) * 55177978011103729661570689362610054078514378590533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH4)) = q11EdgeS004G030082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 3 2 q11EdgeS004G030082P05LogH4 q11EdgeS004G030082P05LogH3 q11EdgeS004G030082P05LogH4_exact hBridge32
theorem q11EdgeS004G030082P05LogH2_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 2 4 = q11EdgeS004G030082P05LogH2 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH2 = N3.frac (15583348243489360948283175492747133802969350404094594940044634353436287072) (77848824588342082830567253030075420539067107218756955572110521872335997985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P05LogH3 = N3.frac (7890056813446744033579414160069293877844967060895) (55177978011103729661570689362610054078514378590533) := rfl
  have hInt19 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55177978011103729661570689362610054078514378590533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15569764917668416566113450606015084107813421443751391114422104374467199597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344315031998116963081 : Int) * (7890056813446744033579414160069293877844967060895 : Int) * (15569764917668416566113450606015084107813421443751391114422104374467199597 : Int) = (2716665164188876433944977346409939031185792068640765124505995793817495 : Int) * 282173531522580221305609 * 55177978011103729661570689362610054078514378590533 := rfl
  have hBridge23 : ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH3) = N3.frac (2716665164188876433944977346409939031185792068640765124505995793817495) (15569764917668416566113450606015084107813421443751391114422104374467199597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15569764917668416566113450606015084107813421443751391114422104374467199597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77848824588342082830567253030075420539067107218756955572110521872335997985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15569764917668416566113450606015084107813421443751391114422104374467199597 + (2716665164188876433944977346409939031185792068640765124505995793817495 : Int) * 5) * (77848824588342082830567253030075420539067107218756955572110521872335997985 : Int) = (15583348243489360948283175492747133802969350404094594940044634353436287072 : Int) * 5 * 15569764917668416566113450606015084107813421443751391114422104374467199597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH3)) = N3.frac (15583348243489360948283175492747133802969350404094594940044634353436287072) (77848824588342082830567253030075420539067107218756955572110521872335997985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77848824588342082830567253030075420539067107218756955572110521872335997985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77848824588342082830567253030075420539067107218756955572110521872335997985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15583348243489360948283175492747133802969350404094594940044634353436287072 : Int) * 77848824588342082830567253030075420539067107218756955572110521872335997985 = (15583348243489360948283175492747133802969350404094594940044634353436287072 : Int) * 77848824588342082830567253030075420539067107218756955572110521872335997985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH3)) = q11EdgeS004G030082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 2 3 q11EdgeS004G030082P05LogH3 q11EdgeS004G030082P05LogH2 q11EdgeS004G030082P05LogH3_exact hBridge32
theorem q11EdgeS004G030082P05LogH1_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 1 5 = q11EdgeS004G030082P05LogH1 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH1 = N3.frac (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787) (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P05LogH2 = N3.frac (15583348243489360948283175492747133802969350404094594940044634353436287072) (77848824588342082830567253030075420539067107218756955572110521872335997985) := rfl
  have hInt19 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77848824588342082830567253030075420539067107218756955572110521872335997985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344315031998116963081 : Int) * (15583348243489360948283175492747133802969350404094594940044634353436287072 : Int) * (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) = (5365581049094839086503547646797511074158274709722619229172148667791259855161490080929141588832 : Int) * 282173531522580221305609 * 77848824588342082830567253030075420539067107218756955572110521872335997985 := rfl
  have hBridge23 : ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH2) = N3.frac (5365581049094839086503547646797511074158274709722619229172148667791259855161490080929141588832) (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 + (5365581049094839086503547646797511074158274709722619229172148667791259855161490080929141588832 : Int) * 3) * (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) = (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787 : Int) * 3 * 21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH2)) = N3.frac (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787) (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787 : Int) * 21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 = (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787 : Int) * 21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH2)) = q11EdgeS004G030082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 1 4 q11EdgeS004G030082P05LogH2 q11EdgeS004G030082P05LogH1 q11EdgeS004G030082P05LogH2_exact hBridge32
theorem q11EdgeS004G030082P05LogH0_exact : hsum (q11EdgeS004G030082P05LogY ^ 2) 0 6 = q11EdgeS004G030082P05LogH0 := by
  have hBridge1 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt2 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge6 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge8 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P05LogH0 = N3.frac (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532) (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P05LogH1 = N3.frac (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787) (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865) := rfl
  have hInt19 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (344315031998116963081 : Int) * (7327658167373882482404162755407999792875841485747784887337510761050315313769874532460791372654787 : Int) * (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) = (2523022856370601452034251834070779215392320702674246534711876521226056882494146859327802677406335376783518349036918747 : Int) * 282173531522580221305609 * 21966877758974362929952977623283606845405049633114186804325015837147572161744139127139586693197865 := rfl
  have hBridge23 : ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH1) = N3.frac (2523022856370601452034251834070779215392320702674246534711876521226056882494146859327802677406335376783518349036918747) (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 + (2523022856370601452034251834070779215392320702674246534711876521226056882494146859327802677406335376783518349036918747 : Int) * 1) * (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) = (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532 : Int) * 1 * 6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH1)) = N3.frac (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532) (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532 : Int) * 6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 = (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532 : Int) * 6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P05LogY ^ 2) * q11EdgeS004G030082P05LogH1)) = q11EdgeS004G030082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 0 5 q11EdgeS004G030082P05LogH1 q11EdgeS004G030082P05LogH0 q11EdgeS004G030082P05LogH1_exact hBridge32
theorem q11EdgeS004G030082P05LogP0_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P05LogP0 := by
  have hBridge1 : q11EdgeS004G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P05LogP1_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P05LogP1 := by
  have hBridge1 : q11EdgeS004G030082P05LogP1 = N3.frac (344315031998116963081) (282173531522580221305609) := rfl
  have hBridge2 : q11EdgeS004G030082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt4 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge8 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge10 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (344315031998116963081 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 1 * 282173531522580221305609 := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogP0 * (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344315031998116963081 : Int) * 282173531522580221305609 = (344315031998116963081 : Int) * 282173531522580221305609 := rfl
  have hBridge19 : (q11EdgeS004G030082P05LogP0 * (q11EdgeS004G030082P05LogY ^ 2)) = q11EdgeS004G030082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 0 q11EdgeS004G030082P05LogP0 q11EdgeS004G030082P05LogP1 q11EdgeS004G030082P05LogP0_exact hBridge19
theorem q11EdgeS004G030082P05LogP2_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P05LogP2 := by
  have hBridge1 : q11EdgeS004G030082P05LogP2 = N3.frac (118552841259864308165958213012038317012561) (79621901891924573826220330970577278612574860881) := rfl
  have hBridge2 : q11EdgeS004G030082P05LogP1 = N3.frac (344315031998116963081) (282173531522580221305609) := rfl
  have hBridge3 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt4 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge8 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge10 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge9.trans hBridge8
  have hInt11 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79621901891924573826220330970577278612574860881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344315031998116963081 : Int) * (344315031998116963081 : Int) * (79621901891924573826220330970577278612574860881 : Int) = (118552841259864308165958213012038317012561 : Int) * 282173531522580221305609 * 282173531522580221305609 := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogP1 * (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (118552841259864308165958213012038317012561) (79621901891924573826220330970577278612574860881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79621901891924573826220330970577278612574860881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79621901891924573826220330970577278612574860881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118552841259864308165958213012038317012561 : Int) * 79621901891924573826220330970577278612574860881 = (118552841259864308165958213012038317012561 : Int) * 79621901891924573826220330970577278612574860881 := rfl
  have hBridge19 : (q11EdgeS004G030082P05LogP1 * (q11EdgeS004G030082P05LogY ^ 2)) = q11EdgeS004G030082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 1 q11EdgeS004G030082P05LogP1 q11EdgeS004G030082P05LogP2 q11EdgeS004G030082P05LogP1_exact hBridge19
theorem q11EdgeS004G030082P05LogP3_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P05LogP3 := by
  have hBridge1 : q11EdgeS004G030082P05LogP3 = N3.frac (40819525331857860204875092458695897013293150774574721850260441) (22467193243388768493670202894682661050235817379150636528747625359981529) := rfl
  have hBridge2 : q11EdgeS004G030082P05LogP2 = N3.frac (118552841259864308165958213012038317012561) (79621901891924573826220330970577278612574860881) := rfl
  have hBridge3 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt4 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge8 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge10 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge9.trans hBridge8
  have hInt11 : (79621901891924573826220330970577278612574860881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22467193243388768493670202894682661050235817379150636528747625359981529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118552841259864308165958213012038317012561 : Int) * (344315031998116963081 : Int) * (22467193243388768493670202894682661050235817379150636528747625359981529 : Int) = (40819525331857860204875092458695897013293150774574721850260441 : Int) * 79621901891924573826220330970577278612574860881 * 282173531522580221305609 := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogP2 * (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (40819525331857860204875092458695897013293150774574721850260441) (22467193243388768493670202894682661050235817379150636528747625359981529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22467193243388768493670202894682661050235817379150636528747625359981529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22467193243388768493670202894682661050235817379150636528747625359981529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40819525331857860204875092458695897013293150774574721850260441 : Int) * 22467193243388768493670202894682661050235817379150636528747625359981529 = (40819525331857860204875092458695897013293150774574721850260441 : Int) * 22467193243388768493670202894682661050235817379150636528747625359981529 := rfl
  have hBridge19 : (q11EdgeS004G030082P05LogP2 * (q11EdgeS004G030082P05LogY ^ 2)) = q11EdgeS004G030082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 2 q11EdgeS004G030082P05LogP2 q11EdgeS004G030082P05LogP3 q11EdgeS004G030082P05LogP2_exact hBridge19
theorem q11EdgeS004G030082P05LogP4_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P05LogP4 := by
  have hBridge1 : q11EdgeS004G030082P05LogP4 = N3.frac (14054776170786585082677149938292715755517472777658667303585165303480915599831778721) (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161) := rfl
  have hBridge2 : q11EdgeS004G030082P05LogP3 = N3.frac (40819525331857860204875092458695897013293150774574721850260441) (22467193243388768493670202894682661050235817379150636528747625359981529) := rfl
  have hBridge3 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt4 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge8 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge10 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge9.trans hBridge8
  have hInt11 : (22467193243388768493670202894682661050235817379150636528747625359981529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40819525331857860204875092458695897013293150774574721850260441 : Int) * (344315031998116963081 : Int) * (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 : Int) = (14054776170786585082677149938292715755517472777658667303585165303480915599831778721 : Int) * 22467193243388768493670202894682661050235817379150636528747625359981529 * 282173531522580221305609 := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogP3 * (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (14054776170786585082677149938292715755517472777658667303585165303480915599831778721) (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14054776170786585082677149938292715755517472777658667303585165303480915599831778721 : Int) * 6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 = (14054776170786585082677149938292715755517472777658667303585165303480915599831778721 : Int) * 6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 := rfl
  have hBridge19 : (q11EdgeS004G030082P05LogP3 * (q11EdgeS004G030082P05LogY ^ 2)) = q11EdgeS004G030082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 3 q11EdgeS004G030082P05LogP3 q11EdgeS004G030082P05LogP4 q11EdgeS004G030082P05LogP3_exact hBridge19
theorem q11EdgeS004G030082P05LogP5_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P05LogP5 := by
  have hBridge1 : q11EdgeS004G030082P05LogP5 = N3.frac (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401) (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049) := rfl
  have hBridge2 : q11EdgeS004G030082P05LogP4 = N3.frac (14054776170786585082677149938292715755517472777658667303585165303480915599831778721) (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161) := rfl
  have hBridge3 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt4 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge8 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge10 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge9.trans hBridge8
  have hInt11 : (6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14054776170786585082677149938292715755517472777658667303585165303480915599831778721 : Int) * (344315031998116963081 : Int) * (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 : Int) = (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401 : Int) * 6339647260887262028846458188537837473421370745487499799227998798599587925467284019376504096161 * 282173531522580221305609 := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogP4 * (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401) (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401 : Int) * 1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 = (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401 : Int) * 1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 := rfl
  have hBridge19 : (q11EdgeS004G030082P05LogP4 * (q11EdgeS004G030082P05LogY ^ 2)) = q11EdgeS004G030082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 4 q11EdgeS004G030082P05LogP4 q11EdgeS004G030082P05LogP5 q11EdgeS004G030082P05LogP4_exact hBridge19
theorem q11EdgeS004G030082P05LogP6_exact : (q11EdgeS004G030082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P05LogP6 := by
  have hBridge1 : q11EdgeS004G030082P05LogP6 = N3.frac (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481) (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841) := rfl
  have hBridge2 : q11EdgeS004G030082P05LogP5 = N3.frac (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401) (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049) := rfl
  have hBridge3 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hInt4 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge8 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge10 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge9.trans hBridge8
  have hInt11 : (1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4839270706970754845494832937691438710036399060402260538521371157280332118818205681651627802478918399401 : Int) * (344315031998116963081 : Int) * (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 : Int) = (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481 : Int) * 1788880656212011188195792270775571083586526848377791657424579585040316147776244990168186856679385909147854671904667049 * 282173531522580221305609 := rfl
  have hBridge15 : (q11EdgeS004G030082P05LogP5 * (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481) (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481 : Int) * 504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 = (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481 : Int) * 504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 := rfl
  have hBridge19 : (q11EdgeS004G030082P05LogP5 * (q11EdgeS004G030082P05LogY ^ 2)) = q11EdgeS004G030082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05LogY ^ 2) 5 q11EdgeS004G030082P05LogP5 q11EdgeS004G030082P05LogP6 q11EdgeS004G030082P05LogP5_exact hBridge19
def q11EdgeS004G030082P05LogPositive : QI := ⟨((171319118391 : Rat) / 274877906944), ((342638236783 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P05LogPositive_exact : logPos q11EdgeS004G030082P05LogArgument q11EdgeS004G030082P05LogK = q11EdgeS004G030082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P05LogArgument q11EdgeS004G030082P05LogK q11EdgeS004G030082P05LogDown q11EdgeS004G030082P05LogUp q11EdgeS004G030082P05LogY q11EdgeS004G030082P05LogH0 q11EdgeS004G030082P05LogP6 q11EdgeS004G030082P05LogPositive
    q11EdgeS004G030082P05LogDown_exact q11EdgeS004G030082P05LogUp_exact q11EdgeS004G030082P05LogY_exact q11EdgeS004G030082P05LogH0_exact q11EdgeS004G030082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P05LogDown = N3.frac (256322179203) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G030082P05LogUp = N3.frac (1025288716813) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082P05LogY = N3.frac (-18555727741) (531200086147) := rfl
  have hBridge7 : q11EdgeS004G030082P05LogH0 = N3.frac (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532) (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785) := rfl
  have hBridge8 : q11EdgeS004G030082P05LogP6 = N3.frac (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481) (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (256322179203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256322179202 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (531200086147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531200086146 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18555727741 : Int) * 1 < (0 : Int) * 531200086147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18555727740 rfl
  have hBridge16 : q11EdgeS004G030082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082P05LogY) = N3.frac (18555727741) (531200086147) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18555727741) (531200086147))
  have hInt18 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18555727741 : Int) * (6200994496630989368550454470071424583842707850331722339510880138685921508927183037792095261071478510574099956498708243532 : Int) * (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) = (-115063965602923980466287740968461787401799514438958816267571458960740281029348709443343433426378671182545188398909973785172116221212 : Int) * 531200086147 * 6198471473774618767098420218237353804627315529629048092976168262164695452044688890932767458394072175197316438149671324785 := rfl
  have hBridge22 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0) = N3.frac (-115063965602923980466287740968461787401799514438958816267571458960740281029348709443343433426378671182545188398909973785172116221212) (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115063965602923980466287740968461787401799514438958816267571458960740281029348709443343433426378671182545188398909973785172116221212 : Int) * (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) = (-230127931205847960932575481936923574803599028877917632535142917921480562058697418886686866852757342365090376797819947570344232442424 : Int) * 1 * 3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) = N3.frac (-230127931205847960932575481936923574803599028877917632535142917921480562058697418886686866852757342365090376797819947570344232442424) (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268136402496475415834746869784309369689085158578433512000254303869682372551538615399810953959608400094612575043825404727472776876282193368594990007468627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18555727741 : Int) * (1666233648318185552288447296748516814326811257925949994928768775117762022901857670448145863714732891966629452766739529514481 : Int) * (268136402496475415834746869784309369689085158578433512000254303869682372551538615399810953959608400094612575043825404727472776876282193368594990007468627 : Int) = (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * 531200086147 * 504774772235773930797308082433377244542424083174371270289330727136122405790665895616182312334997626829013585475888661024270134823951221177841 := rfl
  have hBridge32 : ((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) = N3.frac (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421) (268136402496475415834746869784309369689085158578433512000254303869682372551538615399810953959608400094612575043825404727472776876282193368594990007468627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (531200086147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18555727741 : Int) * (-18555727741 : Int) * (282173531522580221305609 : Int) = (344315031998116963081 : Int) * 531200086147 * 531200086147 := rfl
  have hBridge37 : (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) = N3.frac (344315031998116963081) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082P05LogY ^ 2) = (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogY) := pow_two q11EdgeS004G030082P05LogY
  have hBridge39 : (q11EdgeS004G030082P05LogY ^ 2) = N3.frac (344315031998116963081) (282173531522580221305609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 282173531522580221305609 - (344315031998116963081 : Int) * 1) * (282173531522580221305609 : Int) = (281829216490582104342528 : Int) * 1 * 282173531522580221305609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2)) = N3.frac (281829216490582104342528) (282173531522580221305609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (268136402496475415834746869784309369689085158578433512000254303869682372551538615399810953959608400094612575043825404727472776876282193368594990007468627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (282173531522580221305609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (267809215912009941416358096406118447944762263396464432202421355551081298164475406707816322257686558969626229246789001216983033191124886032712403920093184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (281829216490582104342528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * 282173531522580221305609 * (267809215912009941416358096406118447944762263396464432202421355551081298164475406707816322257686558969626229246789001216983033191124886032712403920093184 : Int) = (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * 268136402496475415834746869784309369689085158578433512000254303869682372551538615399810953959608400094612575043825404727472776876282193368594990007468627 * (281829216490582104342528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))) = N3.frac (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421) (267809215912009941416358096406118447944762263396464432202421355551081298164475406707816322257686558969626229246789001216983033191124886032712403920093184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (267809215912009941416358096406118447944762263396464432202421355551081298164475406707816322257686558969626229246789001216983033191124886032712403920093184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * (133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 : Int) = (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * 1 * 267809215912009941416358096406118447944762263396464432202421355551081298164475406707816322257686558969626229246789001216983033191124886032712403920093184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2)))) = N3.frac (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421) (133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G030082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G030082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1025288716813 : Int) * 274877906944 - (256322179203 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G030082P05LogUp - q11EdgeS004G030082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1025288716812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (256322179203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1025288716812 : Int) = (1 : Int) * 1099511627776 * (256322179203 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082P05LogUp - q11EdgeS004G030082P05LogDown) / q11EdgeS004G030082P05LogDown) = N3.frac (1) (1025288716812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-230127931205847960932575481936923574803599028877917632535142917921480562058697418886686866852757342365090376797819947570344232442424 : Int) * 133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 - (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * 3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395) * (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) = (-10809462424057118403007793299336080490821831336208387777729376452584618829580193822692770266651813982711655503396122720814943380565836365677496244308722567 : Int) * 3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 * 133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) = N3.frac (-10809462424057118403007793299336080490821831336208387777729376452584618829580193822692770266651813982711655503396122720814943380565836365677496244308722567) (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10809462424057118403007793299336080490821831336208387777729376452584618829580193822692770266651813982711655503396122720814943380565836365677496244308722567 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760) * (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 : Int) = (9192710616329140336405396473675660358208013326716447384275139872984967740057937577406785316761605764290143412634045043476381583093911907829987553910688337101672974367017 : Int) * 154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogK : Rat) * L2.lo)) = N3.frac (9192710616329140336405396473675660358208013326716447384275139872984967740057937577406785316761605764290143412634045043476381583093911907829987553910688337101672974367017) (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-230127931205847960932575481936923574803599028877917632535142917921480562058697418886686866852757342365090376797819947570344232442424 : Int) * 133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 + (30918177931085393647384147538092912552208957898767656444678564079427247310196277695968296105345874433870342182971437889933143352917421 : Int) * 3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395) * (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) = (-10809462424057118331586802278528821165364450523213759782126683706431332442372710799215828980098412505024891500047152778574452937901814839931935099069480057 : Int) * 3292628580848799540344763749155288881511348216568301277942546646479853504828157846157299961084049377738950168668324605005527616253395 * 133904607956004970708179048203059223972381131698232216101210677775540649082237703353908161128843279484813114623394500608491516595562443016356201960046592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) = N3.frac (-10809462424057118331586802278528821165364450523213759782126683706431332442372710799215828980098412505024891500047152778574452937901814839931935099069480057) (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1025288716812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10809462424057118331586802278528821165364450523213759782126683706431332442372710799215828980098412505024891500047152778574452937901814839931935099069480057 : Int) * 1025288716812 + (1 : Int) * 154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760) * (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) = (-10809462423906273189478850428431321508111455180584174079267710060148257839561132726404011208907250877243365475677681403643208798705965677147581290280467577 : Int) * 154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 * 1025288716812 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogUp - q11EdgeS004G030082P05LogDown) / q11EdgeS004G030082P05LogDown)) = N3.frac (-10809462423906273189478850428431321508111455180584174079267710060148257839561132726404011208907250877243365475677681403643208798705965677147581290280467577) (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10809462423906273189478850428431321508111455180584174079267710060148257839561132726404011208907250877243365475677681403643208798705965677147581290280467577 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760) * (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 : Int) = (9192710616343526057009682924356769283443601682381534807804742553148143246613109489516113444377968112164027037075406976705512683676978021944054884814326186116326315017943 : Int) * 154659822189185741167946800674533403688100207111458209596898332830749449689984547373763926103813987804959147390020648202807701667874621683891413263853813760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogUp - q11EdgeS004G030082P05LogDown) / q11EdgeS004G030082P05LogDown)) + ((q11EdgeS004G030082P05LogK : Rat) * L2.hi)) = N3.frac (9192710616343526057009682924356769283443601682381534807804742553148143246613109489516113444377968112164027037075406976705512683676978021944054884814326186116326315017943) (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (685276473564 : Int) * 14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 ≤ (9192710616329140336405396473675660358208013326716447384275139872984967740057937577406785316761605764290143412634045043476381583093911907829987553910688337101672974367017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9040601751123873056077547511258501693504246777505082448960977056890333174797780481593079775422717267638871321941437036396400164337415330523350056015066059106384915464192 rfl
  have hInt115 : (9192710616329140336405396473675660358208013326716447384275139872984967740057937577406785316761605764290143412634045043476381583093911907829987553910688337101672974367017 : Int) * 1099511627776 < ((685276473564 : Int)+1) * 14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5708908269054515650887593849456735322038756982971812844932678036374194116498658438786933318889377211441247562147141016392115085665886450548447626160933940893615084535807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogK : Rat) * L2.lo))) = N3.frac (685276473564) 1099511627776 := root129_rdn_cert (685276473564 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((685276473566 : Int)-1) * 14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 < (9192710616343526057009682924356769283443601682381534807804742553148143246613109489516113444377968112164027037075406976705512683676978021944054884814326186116326315017943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10108358809295222100480024429086901900352747155407553343812728469276233318343116830381890643761579456871270304977019367801290744919252691374032743943878314562262577184767 rfl
  have hInt119 : (9192710616343526057009682924356769283443601682381534807804742553148143246613109489516113444377968112164027037075406976705512683676978021944054884814326186116326315017943 : Int) * 1099511627776 ≤ (685276473566 : Int) * 14749510020178388706965141360715237015543003760476895293893655093264527291296438920380013094312094479080118884088578052788515250003301781071797682176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4641151210883166606485116931628335115190256605069341950080926623988293972953322089998122450550515022208848579111558684987224505084049089697764938232121685437737422815232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogUp - q11EdgeS004G030082P05LogDown) / q11EdgeS004G030082P05LogDown)) + ((q11EdgeS004G030082P05LogK : Rat) * L2.hi))) = N3.frac (685276473566) 1099511627776 := root129_rup_cert (685276473566 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082P05LogPositive.lo = N3.frac (171319118391) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G030082P05LogPositive.hi = N3.frac (342638236783) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (685276473564 : Int) * 274877906944 = (171319118391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogK : Rat) * L2.lo))) = q11EdgeS004G030082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (685276473566 : Int) * 549755813888 = (342638236783 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082P05LogY * q11EdgeS004G030082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P05LogY) * q11EdgeS004G030082P05LogP6) / ((1 : Rat) - (q11EdgeS004G030082P05LogY ^ 2))))) + ((q11EdgeS004G030082P05LogUp - q11EdgeS004G030082P05LogDown) / q11EdgeS004G030082P05LogDown)) + ((q11EdgeS004G030082P05LogK : Rat) * L2.hi))) = q11EdgeS004G030082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082P05LogValue : QI := ⟨((171319118391 : Rat) / 274877906944), ((342638236783 : Rat) / 549755813888)⟩
theorem q11EdgeS004G030082P05LogValue_exact : logI q11EdgeS004G030082P05LogArgument = q11EdgeS004G030082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P05LogArgument q11EdgeS004G030082P05LogK q11EdgeS004G030082P05LogPositive q11EdgeS004G030082P05LogValue q11EdgeS004G030082P05LogK_exact q11EdgeS004G030082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P05LogArgument = N3.frac (18540468420196004218958639844701106376081769) (9941326905361798097662132981504695006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9941326905361798097662132981504695006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9941326905361798097662132981504695006249999 rfl
  have hInt7 : (0 : Int) * 9941326905361798097662132981504695006250000 < (18540468420196004218958639844701106376081769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18540468420196004218958639844701106376081768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P05LogPositive.lo = N3.frac (171319118391) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G030082P05LogPositive.hi = N3.frac (342638236783) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G030082P05LogValue.lo = N3.frac (171319118391) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G030082P05LogValue.hi = N3.frac (342638236783) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (171319118391 : Int) * 274877906944 = (171319118391 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G030082P05LogPositive.lo = q11EdgeS004G030082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (342638236783 : Int) * 549755813888 = (342638236783 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G030082P05LogPositive.hi = q11EdgeS004G030082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P05AtanMagnitude : Rat := ((3159057746590047174637 : Rat) / 2925888339275000000000)
def q11EdgeS004G030082P05AtanReduced : Rat := ((2925888339275000000000 : Rat) / 3159057746590047174637)
def q11EdgeS004G030082P05AtanRatio : Rat := ((2226380117329858476089 : Rat) / 21413896004185188698548)
def q11EdgeS004G030082P05AtanDown : Rat := ((28578765237 : Rat) / 274877906944)
def q11EdgeS004G030082P05AtanUp : Rat := ((114315060949 : Rat) / 1099511627776)
def q11EdgeS004G030082P05AtanIndex : Nat := 3
theorem q11EdgeS004G030082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P05AtanArgument = q11EdgeS004G030082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P05AtanArgument = N3.frac (3159057746590047174637) (2925888339275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt5 : (0 : Int) * 2925888339275000000000 ≤ (3159057746590047174637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3159057746590047174637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P05AtanMagnitude = N3.frac (3159057746590047174637) (2925888339275000000000) := rfl
  have hInt8 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3159057746590047174637 : Int) * 2925888339275000000000 = (3159057746590047174637 : Int) * 2925888339275000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P05AtanArgument = q11EdgeS004G030082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P05AtanMagnitude = q11EdgeS004G030082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P05AtanMagnitude = N3.frac (3159057746590047174637) (2925888339275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt5 : (1 : Int) * 2925888339275000000000 < (3159057746590047174637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233169407315047174636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2925888339275000000000 * (3159057746590047174637 : Int) = (2925888339275000000000 : Int) * 1 * (3159057746590047174637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082P05AtanMagnitude) = N3.frac (2925888339275000000000) (3159057746590047174637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082P05AtanReduced = N3.frac (2925888339275000000000) (3159057746590047174637) := rfl
  have hInt14 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2925888339275000000000 : Int) * 3159057746590047174637 = (2925888339275000000000 : Int) * 3159057746590047174637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082P05AtanMagnitude) = q11EdgeS004G030082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082P05AtanIndex_exact : atIdx q11EdgeS004G030082P05AtanReduced = q11EdgeS004G030082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P05AtanReduced = N3.frac (2925888339275000000000) (3159057746590047174637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3159057746590047174637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3159057746590047174636 rfl
  have hInt12 : (1 : Int) * 3159057746590047174637 ≤ (2925888339275000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20248048967609952825363 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3159057746590047174637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3159057746590047174636 rfl
  have hInt24 : (3 : Int) * 3159057746590047174637 ≤ (2925888339275000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13929933474429858476089 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3159057746590047174637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3159057746590047174636 rfl
  have hInt36 : (5 : Int) * 3159057746590047174637 ≤ (2925888339275000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7611817981249764126815 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P05AtanIndex]
theorem q11EdgeS004G030082P05AtanRatio_exact : (q11EdgeS004G030082P05AtanReduced - (q11EdgeS004G030082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P05AtanReduced * ((q11EdgeS004G030082P05AtanIndex : Rat) / 4)) = q11EdgeS004G030082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P05AtanReduced = N3.frac (2925888339275000000000) (3159057746590047174637) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12636230986360188698548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2925888339275000000000 : Int) * 4 - (3 : Int) * 3159057746590047174637) * (12636230986360188698548 : Int) = (2226380117329858476089 : Int) * 3159057746590047174637 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P05AtanReduced - ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2226380117329858476089) (12636230986360188698548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2925888339275000000000 : Int) * (3 : Int) * (3159057746590047174637 : Int) = (2194416254456250000000 : Int) * 3159057746590047174637 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P05AtanReduced * ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2194416254456250000000) (3159057746590047174637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3159057746590047174637 + (2194416254456250000000 : Int) * 1) * (3159057746590047174637 : Int) = (5353474001046297174637 : Int) * 1 * 3159057746590047174637 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P05AtanReduced * ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5353474001046297174637) (3159057746590047174637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12636230986360188698548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3159057746590047174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21413896004185188698548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5353474001046297174637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2226380117329858476089 : Int) * 3159057746590047174637 * (21413896004185188698548 : Int) = (2226380117329858476089 : Int) * 12636230986360188698548 * (5353474001046297174637 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P05AtanReduced - ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P05AtanReduced * ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2226380117329858476089) (21413896004185188698548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P05AtanRatio = N3.frac (2226380117329858476089) (21413896004185188698548) := rfl
  have hInt35 : (21413896004185188698548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21413896004185188698548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2226380117329858476089 : Int) * 21413896004185188698548 = (2226380117329858476089 : Int) * 21413896004185188698548 := rfl
  have hBridge38 : ((q11EdgeS004G030082P05AtanReduced - ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P05AtanReduced * ((q11EdgeS004G030082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P05AtanDown_exact : rdn q11EdgeS004G030082P05AtanRatio = q11EdgeS004G030082P05AtanDown := by
  have hBridge1 : q11EdgeS004G030082P05AtanRatio = N3.frac (2226380117329858476089) (21413896004185188698548) := rfl
  have hInt2 : 0 < (21413896004185188698548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114315060948 : Int) * 21413896004185188698548 ≤ (2226380117329858476089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911050618931745144560 rfl
  have hInt4 : (2226380117329858476089 : Int) * 1099511627776 < ((114315060948 : Int)+1) * 21413896004185188698548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20502845385253443553987 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P05AtanRatio) = N3.frac (114315060948) 1099511627776 := root129_rdn_cert (114315060948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114315060948 : Int) * 274877906944 = (28578765237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P05AtanRatio) = q11EdgeS004G030082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P05AtanUp_exact : rup q11EdgeS004G030082P05AtanRatio = q11EdgeS004G030082P05AtanUp := by
  have hBridge1 : q11EdgeS004G030082P05AtanRatio = N3.frac (2226380117329858476089) (21413896004185188698548) := rfl
  have hInt2 : 0 < (21413896004185188698548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114315060949 : Int)-1) * 21413896004185188698548 < (2226380117329858476089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 911050618931745144559 rfl
  have hInt4 : (2226380117329858476089 : Int) * 1099511627776 ≤ (114315060949 : Int) * 21413896004185188698548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20502845385253443553988 rfl
  have hBridge5 : (rup q11EdgeS004G030082P05AtanRatio) = N3.frac (114315060949) 1099511627776 := root129_rup_cert (114315060949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P05AtanUp = N3.frac (114315060949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114315060949 : Int) * 1099511627776 = (114315060949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P05AtanRatio) = q11EdgeS004G030082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P05AtanH0 : Rat := ((85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047 : Rat) / (35 * 2 ^ 380))
def q11EdgeS004G030082P05AtanH1 : Rat := ((1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931 : Rat) / (105 * 2 ^ 304))
def q11EdgeS004G030082P05AtanH2 : Rat := ((2996394331729095267316956779200985358751752648021452916316612311946447 : Rat) / (35 * 2 ^ 228))
def q11EdgeS004G030082P05AtanH3 : Rat := ((5661417384863686324556538952536010944782744421 : Rat) / (7 * 2 ^ 152))
def q11EdgeS004G030082P05AtanH4 : Rat := ((74889617143892138237725 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G030082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P05AtanP1 : Rat := ((816745822471559666169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G030082P05AtanP2 : Rat := ((667073738524744458556859510593418723136561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G030082P05AtanP3 : Rat := ((544829689220570549592802446141244809138826184368852941758704809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G030082P05AtanP4 : Rat := ((444987372629379139203977465330936500130855708487071342991323824059246437481854906721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G030082P05AtanP5 : Rat := ((363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G030082P05AtanP6 : Rat := ((296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G030082P05AtanH6_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 6 0 = q11EdgeS004G030082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P05AtanH5_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 5 1 = q11EdgeS004G030082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-816745822471559666169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH6)) = q11EdgeS004G030082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P05AtanDown ^ 2) 5 0 q11EdgeS004G030082P05AtanH6 q11EdgeS004G030082P05AtanH5 q11EdgeS004G030082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1bc5039aa94700d : q11EdgeS004G030082P05AtanH4 = N3.frac (74889617143892138237725) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanH4_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 4 2 = q11EdgeS004G030082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH4 = N3.frac (74889617143892138237725) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1bc5039aa94700d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-816745822471559666169 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-74249620224687242379 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH5) = N3.frac (-74249620224687242379) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-74249620224687242379 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (74889617143892138237725 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH5)) = N3.frac (74889617143892138237725) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (74889617143892138237725 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (74889617143892138237725 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH5)) = q11EdgeS004G030082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P05AtanDown ^ 2) 4 1 q11EdgeS004G030082P05AtanH5 q11EdgeS004G030082P05AtanH4 q11EdgeS004G030082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c42627cd7160fdb : q11EdgeS004G030082P05AtanH3 = N3.frac (5661417384863686324556538952536010944782744421) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanH3_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 3 3 = q11EdgeS004G030082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH3 = N3.frac (5661417384863686324556538952536010944782744421) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3c42627cd7160fdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P05AtanH4 = N3.frac (74889617143892138237725) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b1bc5039aa94700d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-816745822471559666169 : Int) * (74889617143892138237725 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-6796197994307599953800703608852800106891725 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH4) = N3.frac (-6796197994307599953800703608852800106891725) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-6796197994307599953800703608852800106891725 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5661417384863686324556538952536010944782744421 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH4)) = N3.frac (5661417384863686324556538952536010944782744421) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5661417384863686324556538952536010944782744421 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5661417384863686324556538952536010944782744421 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH4)) = q11EdgeS004G030082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P05AtanDown ^ 2) 3 2 q11EdgeS004G030082P05AtanH4 q11EdgeS004G030082P05AtanH3 q11EdgeS004G030082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dc9a0455ff1b3fbe : q11EdgeS004G030082P05AtanH2 = N3.frac (2996394331729095267316956779200985358751752648021452916316612311946447) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanH2_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 2 4 = q11EdgeS004G030082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH2 = N3.frac (2996394331729095267316956779200985358751752648021452916316612311946447) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc9a0455ff1b3fbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P05AtanH3 = N3.frac (5661417384863686324556538952536010944782744421) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3c42627cd7160fdb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-816745822471559666169 : Int) * (5661417384863686324556538952536010944782744421 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-4623938998355277937149782109042655339121505460618240313398407193149 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH3) = N3.frac (-4623938998355277937149782109042655339121505460618240313398407193149) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-4623938998355277937149782109042655339121505460618240313398407193149 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (2996394331729095267316956779200985358751752648021452916316612311946447 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH3)) = N3.frac (2996394331729095267316956779200985358751752648021452916316612311946447) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (2996394331729095267316956779200985358751752648021452916316612311946447 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (2996394331729095267316956779200985358751752648021452916316612311946447 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH3)) = q11EdgeS004G030082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P05AtanDown ^ 2) 2 3 q11EdgeS004G030082P05AtanH3 q11EdgeS004G030082P05AtanH2 q11EdgeS004G030082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d381017c56225dd4 : q11EdgeS004G030082P05AtanH1 = N3.frac (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanH1_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 1 5 = q11EdgeS004G030082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH1 = N3.frac (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d381017c56225dd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P05AtanH2 = N3.frac (2996394331729095267316956779200985358751752648021452916316612311946447) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dc9a0455ff1b3fbe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-816745822471559666169 : Int) * (2996394331729095267316956779200985358751752648021452916316612311946447 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-2447292552917199306201953607967363245156683208777791417015966830544634469924895837925651543 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH2) = N3.frac (-2447292552917199306201953607967363245156683208777791417015966830544634469924895837925651543) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-2447292552917199306201953607967363245156683208777791417015966830544634469924895837925651543 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH2)) = N3.frac (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH2)) = q11EdgeS004G030082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P05AtanDown ^ 2) 1 4 q11EdgeS004G030082P05AtanH2 q11EdgeS004G030082P05AtanH1 q11EdgeS004G030082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66eaf6c856fab7eb : q11EdgeS004G030082P05AtanH0 = N3.frac (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanH0_exact : hsum (-q11EdgeS004G030082P05AtanDown ^ 2) 0 6 = q11EdgeS004G030082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge8 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (-816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P05AtanH0 = N3.frac (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_66eaf6c856fab7eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P05AtanH1 = N3.frac (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d381017c56225dd4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-816745822471559666169 : Int) * (1133398269088560610391723724685349680453352250826590926105190751146819624457693867948925575931 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-308566100491526178646378069616027242684137092212175932458759083311564978284097032805877580521393907870082807126113 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH1) = N3.frac (-308566100491526178646378069616027242684137092212175932458759083311564978284097032805877580521393907870082807126113) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-308566100491526178646378069616027242684137092212175932458759083311564978284097032805877580521393907870082807126113 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH1)) = N3.frac (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P05AtanDown ^ 2)) * q11EdgeS004G030082P05AtanH1)) = q11EdgeS004G030082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P05AtanDown ^ 2) 0 5 q11EdgeS004G030082P05AtanH1 q11EdgeS004G030082P05AtanH0 q11EdgeS004G030082P05AtanH1_exact hBridge33
theorem q11EdgeS004G030082P05AtanP0_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a108594efd5d2286 : q11EdgeS004G030082P05AtanP1 = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanP1_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP1 = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a108594efd5d2286
  have hBridge2 : q11EdgeS004G030082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge10 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (816745822471559666169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05AtanP0 * (q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (816745822471559666169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (816745822471559666169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P05AtanP0 * (q11EdgeS004G030082P05AtanDown ^ 2)) = q11EdgeS004G030082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05AtanDown ^ 2) 0 q11EdgeS004G030082P05AtanP0 q11EdgeS004G030082P05AtanP1 q11EdgeS004G030082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3bf72aaa590ed4fc : q11EdgeS004G030082P05AtanP2 = N3.frac (667073738524744458556859510593418723136561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanP2_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP2 = N3.frac (667073738524744458556859510593418723136561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3bf72aaa590ed4fc
  have hBridge2 : q11EdgeS004G030082P05AtanP1 = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a108594efd5d2286
  have hBridge3 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge10 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (816745822471559666169 : Int) * (816745822471559666169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (667073738524744458556859510593418723136561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05AtanP1 * (q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (667073738524744458556859510593418723136561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (667073738524744458556859510593418723136561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (667073738524744458556859510593418723136561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P05AtanP1 * (q11EdgeS004G030082P05AtanDown ^ 2)) = q11EdgeS004G030082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05AtanDown ^ 2) 1 q11EdgeS004G030082P05AtanP1 q11EdgeS004G030082P05AtanP2 q11EdgeS004G030082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18810bd00c2aeca5 : q11EdgeS004G030082P05AtanP3 = N3.frac (544829689220570549592802446141244809138826184368852941758704809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanP3_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP3 = N3.frac (544829689220570549592802446141244809138826184368852941758704809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_18810bd00c2aeca5
  have hBridge2 : q11EdgeS004G030082P05AtanP2 = N3.frac (667073738524744458556859510593418723136561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3bf72aaa590ed4fc
  have hBridge3 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge10 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (667073738524744458556859510593418723136561 : Int) * (816745822471559666169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (544829689220570549592802446141244809138826184368852941758704809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05AtanP2 * (q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (544829689220570549592802446141244809138826184368852941758704809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544829689220570549592802446141244809138826184368852941758704809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (544829689220570549592802446141244809138826184368852941758704809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P05AtanP2 * (q11EdgeS004G030082P05AtanDown ^ 2)) = q11EdgeS004G030082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05AtanDown ^ 2) 2 q11EdgeS004G030082P05AtanP2 q11EdgeS004G030082P05AtanP3 q11EdgeS004G030082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ade6ae799849f164 : q11EdgeS004G030082P05AtanP4 = N3.frac (444987372629379139203977465330936500130855708487071342991323824059246437481854906721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanP4_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP4 = N3.frac (444987372629379139203977465330936500130855708487071342991323824059246437481854906721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ade6ae799849f164
  have hBridge2 : q11EdgeS004G030082P05AtanP3 = N3.frac (544829689220570549592802446141244809138826184368852941758704809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_18810bd00c2aeca5
  have hBridge3 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge10 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544829689220570549592802446141244809138826184368852941758704809 : Int) * (816745822471559666169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (444987372629379139203977465330936500130855708487071342991323824059246437481854906721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05AtanP3 * (q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (444987372629379139203977465330936500130855708487071342991323824059246437481854906721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444987372629379139203977465330936500130855708487071342991323824059246437481854906721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (444987372629379139203977465330936500130855708487071342991323824059246437481854906721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P05AtanP3 * (q11EdgeS004G030082P05AtanDown ^ 2)) = q11EdgeS004G030082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05AtanDown ^ 2) 3 q11EdgeS004G030082P05AtanP3 q11EdgeS004G030082P05AtanP4 q11EdgeS004G030082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aff463eb9eb277ab : q11EdgeS004G030082P05AtanP5 = N3.frac (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanP5_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP5 = N3.frac (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aff463eb9eb277ab
  have hBridge2 : q11EdgeS004G030082P05AtanP4 = N3.frac (444987372629379139203977465330936500130855708487071342991323824059246437481854906721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ade6ae799849f164
  have hBridge3 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge10 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (444987372629379139203977465330936500130855708487071342991323824059246437481854906721 : Int) * (816745822471559666169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05AtanP4 * (q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P05AtanP4 * (q11EdgeS004G030082P05AtanDown ^ 2)) = q11EdgeS004G030082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05AtanDown ^ 2) 4 q11EdgeS004G030082P05AtanP4 q11EdgeS004G030082P05AtanP5 q11EdgeS004G030082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6d151f758eda1c6 : q11EdgeS004G030082P05AtanP6 = N3.frac (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanP6_exact : (q11EdgeS004G030082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P05AtanP6 = N3.frac (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f6d151f758eda1c6
  have hBridge2 : q11EdgeS004G030082P05AtanP5 = N3.frac (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aff463eb9eb277ab
  have hBridge3 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28578765237 : Int) * (28578765237 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (816745822471559666169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P05AtanDown ^ 2) = (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanDown) := pow_two q11EdgeS004G030082P05AtanDown
  have hBridge10 : (q11EdgeS004G030082P05AtanDown ^ 2) = N3.frac (816745822471559666169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363441577647640663285335435235952427777634040301509003114564058102927768618443936411222498470249394421849 : Int) * (816745822471559666169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P05AtanP5 * (q11EdgeS004G030082P05AtanDown ^ 2)) = N3.frac (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P05AtanP5 * (q11EdgeS004G030082P05AtanDown ^ 2)) = q11EdgeS004G030082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P05AtanDown ^ 2) 5 q11EdgeS004G030082P05AtanP5 q11EdgeS004G030082P05AtanP6 q11EdgeS004G030082P05AtanP5_exact hBridge19
def q11EdgeS004G030082P05AtanSeries : QI := ⟨((2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857 : Rat) / (455 * 2 ^ 494)), ((2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS004G030082P05AtanShifted : QI := ⟨((1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569 : Rat) / (43392181396484375 * 2 ^ 494)), ((1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS004G030082P05AtanPositive : QI := ⟨((1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569 : Rat) / (43392181396484375 * 2 ^ 494)), ((1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS004G030082P05AtanValue : QI := ⟨((905666060401 : Rat) / 1099511627776), ((905666060403 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_35c9a04dae3d22bc : q11EdgeS004G030082P05AtanSeries.lo = N3.frac (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1931132e34a692fb : q11EdgeS004G030082P05AtanSeries.hi = N3.frac (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanSeries_exact : atser q11EdgeS004G030082P05AtanRatio = q11EdgeS004G030082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P05AtanRatio q11EdgeS004G030082P05AtanDown q11EdgeS004G030082P05AtanUp q11EdgeS004G030082P05AtanH0 q11EdgeS004G030082P05AtanP6 q11EdgeS004G030082P05AtanSeries
    q11EdgeS004G030082P05AtanDown_exact q11EdgeS004G030082P05AtanUp_exact q11EdgeS004G030082P05AtanH0_exact q11EdgeS004G030082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P05AtanDown = N3.frac (28578765237) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G030082P05AtanUp = N3.frac (114315060949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082P05AtanH0 = N3.frac (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_66eaf6c856fab7eb
  have hBridge7 : q11EdgeS004G030082P05AtanP6 = N3.frac (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f6d151f758eda1c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (28578765237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28578765237 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (28578765237 : Int) * (85883322454121397098214022149448127955927792561930988653678132738475951396866051179662829852039359056394415921670047 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (2454439310189906110768311570990596177961597066151060508128778052093428132141257094198810923156508288156645856303143254187756139 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanH0) = N3.frac (2454439310189906110768311570990596177961597066151060508128778052093428132141257094198810923156508288156645856303143254187756139) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28578765237 : Int) * (296839390256183488923062634086818242211191394050823289198435459422583309487879335216333146528295929475888193876619525199726481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) = N3.frac (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) / (13 : Rat)) = N3.frac (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2454439310189906110768311570990596177961597066151060508128778052093428132141257094198810923156508288156645856303143254187756139 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanH0) - ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) / (13 : Rat))) = N3.frac (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2454439310189906110768311570990596177961597066151060508128778052093428132141257094198810923156508288156645856303143254187756139 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8483303247225693217527796974614012420442642624653237228574244902534247977928618218131211602613690946154117144859850353853388637111140997 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (2410878481997425970305362151871581687001806438076716526763910924042442053974764429056683165536208240329417468814240775921255269847557435343036192921647 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanH0) + ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) / (13 : Rat))) = N3.frac (2410878481997425970305362151871581687001806438076716526763910924042442053974764429056683165536208240329417468814240775921255269847557435343036192921647) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114315060949 : Int) * 274877906944 - (28578765237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G030082P05AtanUp - q11EdgeS004G030082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((2410878481997425970305362151871581687001806438076716526763910924042442053974764429056683165536208240329417468814240775921255269847557435343036192921647 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanH0) + ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P05AtanUp - q11EdgeS004G030082P05AtanDown)) = N3.frac (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082P05AtanSeries.lo = N3.frac (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35c9a04dae3d22bc
  have hBridge52 : q11EdgeS004G030082P05AtanSeries.hi = N3.frac (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1931132e34a692fb
  have hInt53 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanH0) - ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) / (13 : Rat))) = q11EdgeS004G030082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanH0) + ((q11EdgeS004G030082P05AtanDown * q11EdgeS004G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P05AtanUp - q11EdgeS004G030082P05AtanDown)) = q11EdgeS004G030082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_90cf807855c3b3f3 : q11EdgeS004G030082P05AtanShifted.lo = N3.frac (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d886f96708c33992 : q11EdgeS004G030082P05AtanShifted.hi = N3.frac (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanShifted_exact : atanS q11EdgeS004G030082P05AtanReduced = q11EdgeS004G030082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P05AtanReduced q11EdgeS004G030082P05AtanRatio q11EdgeS004G030082P05AtanIndex q11EdgeS004G030082P05AtanSeries q11EdgeS004G030082P05AtanShifted
    q11EdgeS004G030082P05AtanIndex_exact q11EdgeS004G030082P05AtanRatio_exact q11EdgeS004G030082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P05AtanSeries.lo = N3.frac (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35c9a04dae3d22bc
  have hBridge9 : q11EdgeS004G030082P05AtanSeries.hi = N3.frac (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1931132e34a692fb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((643501108793284386802 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (2410878481996832139078056353346354741213583457207285541780185197436441856831587031698228162260939055517234510448009987721115080322787698138438413051857 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P05AtanSeries.lo) = N3.frac (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((643501108793284386803 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (2410878482018591513956850224524377996287505130117094563187125625957839048574904645126545313063466923726202263843370180550429740948981962942461451704367 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P05AtanSeries.hi) = N3.frac (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P05AtanShifted.lo = N3.frac (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90cf807855c3b3f3
  have hBridge21 : q11EdgeS004G030082P05AtanShifted.hi = N3.frac (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d886f96708c33992
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P05AtanSeries.lo) = q11EdgeS004G030082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P05AtanSeries.hi) = q11EdgeS004G030082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5607af5437acd0d7 : q11EdgeS004G030082P05AtanPositive.lo = N3.frac (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9c7ad7c62a4bac5 : q11EdgeS004G030082P05AtanPositive.hi = N3.frac (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P05AtanPositive_exact : atanP q11EdgeS004G030082P05AtanMagnitude = q11EdgeS004G030082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P05AtanMagnitude q11EdgeS004G030082P05AtanReduced q11EdgeS004G030082P05AtanShifted q11EdgeS004G030082P05AtanPositive
    q11EdgeS004G030082P05AtanReduced_exact q11EdgeS004G030082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P05AtanMagnitude = N3.frac (3159057746590047174637) (2925888339275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt7 : (1 : Int) * 2925888339275000000000 < (3159057746590047174637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233169407315047174636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082P05AtanShifted.lo = N3.frac (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90cf807855c3b3f3
  have hBridge24 : q11EdgeS004G030082P05AtanShifted.hi = N3.frac (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d886f96708c33992
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (1658085128426960164240019320938037968860533611437128773266285170028512798738061366884016254600515408292343429737079991419313166436465832269415568150731685417191860991 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P05AtanShifted.hi) = N3.frac (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (1658085128424885028541503845423527347915456984334210841315741707459515930081802746812760036452155885341923908242406294167367742771785004443501739054341351863282701569 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P05AtanShifted.lo) = N3.frac (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082P05AtanPositive.lo = N3.frac (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5607af5437acd0d7
  have hBridge46 : q11EdgeS004G030082P05AtanPositive.hi = N3.frac (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9c7ad7c62a4bac5
  have hInt47 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P05AtanShifted.hi) = q11EdgeS004G030082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P05AtanShifted.lo) = q11EdgeS004G030082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082P05AtanValue_exact : atanI q11EdgeS004G030082P05AtanArgument = q11EdgeS004G030082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P05AtanArgument q11EdgeS004G030082P05AtanMagnitude q11EdgeS004G030082P05AtanPositive q11EdgeS004G030082P05AtanValue
    q11EdgeS004G030082P05AtanMagnitude_exact q11EdgeS004G030082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P05AtanArgument = N3.frac (3159057746590047174637) (2925888339275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt7 : (0 : Int) * 2925888339275000000000 ≤ (3159057746590047174637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3159057746590047174637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P05AtanPositive.lo = N3.frac (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5607af5437acd0d7
  have hBridge10 : q11EdgeS004G030082P05AtanPositive.hi = N3.frac (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9c7ad7c62a4bac5
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (905666060401 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) ≤ (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1596647369500704565125157330191551399224450776041104941718911872731889983943282017049672439474642721651663571796026036033206225764772297146453826562374104174552940544 rfl
  have hInt13 : (1828090146551497050913334156408949234193435836514586411600462048924818686529885698315339322933965022493513158281861932166827393863555040585876823743501502848232461569 : Int) * 1099511627776 < ((905666060401 : Int)+1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 622720740489571161872696950364527771268693216009772985845020028251772736623895103504607680672058601594775887048098984931526319444721718188486845437625895825447059455 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P05AtanPositive.lo) = N3.frac (905666060401) 1099511627776 := root129_rdn_cert (905666060401 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((905666060403 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1658915101442371324061310353609556736079681198278091167967131713166457341741379689326851811504245230432803611608560762285344189201903699651591384943879648889196773375 rfl
  have hInt17 : (1828090146553572186622946472473411233773501735020284739403471231454069944823963977891513854685160431046704080377269136035005014822456493516614315565939306478816324351 : Int) * 1099511627776 ≤ (905666060403 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 560453008547904402936543926946522434413462793772786759596800187817205378825797431227428308642456092813635847235564258679388356007590315683349287056120351110803226624 rfl
  have hBridge18 : (rup q11EdgeS004G030082P05AtanPositive.hi) = N3.frac (905666060403) 1099511627776 := root129_rup_cert (905666060403 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P05AtanValue.lo = N3.frac (905666060401) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082P05AtanValue.hi = N3.frac (905666060403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (905666060401 : Int) * 1099511627776 = (905666060401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P05AtanPositive.lo) = q11EdgeS004G030082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (905666060403 : Int) * 1099511627776 = (905666060403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P05AtanPositive.hi) = q11EdgeS004G030082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P05 : EV := ⟨⟨((82103420635 : Rat) / 1099511627776), ((41051710319 : Rat) / 549755813888)⟩, ⟨((171319118391 : Rat) / 549755813888), ((342638236783 : Rat) / 1099511627776)⟩, ⟨((905666060401 : Rat) / 1099511627776), ((905666060403 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082P05AtU_exact : edge q11EdgeS004G030082P05U q11EdgeS004G030082Y = q11EdgeS004G030082P05 := by
  refine q11Edge082_exact q11EdgeS004G030082P05U q11EdgeS004G030082Y q11EdgeS004G030082P05LogArgument q11EdgeS004G030082P05AtanArgument q11EdgeS004G030082P05LogValue q11EdgeS004G030082P05AtanValue q11EdgeS004G030082P05
    q11EdgeS004G030082P05LogArgument_exact q11EdgeS004G030082P05AtanArgument_exact q11EdgeS004G030082P05LogValue_exact q11EdgeS004G030082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P05U = N3.frac (3159057746590047174637) (3152986981476739002500) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (3152986981476739002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3152986981476739002499 rfl
  have hInt18 : (0 : Int) * 3152986981476739002500 ≤ (3159057746590047174637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3159057746590047174637 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P05LogValue.lo = N3.frac (171319118391) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G030082P05LogValue.hi = N3.frac (342638236783) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (171319118391 : Int) * (549755813888 : Int) = (171319118391 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) = N3.frac (171319118391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (342638236783 : Int) * (1099511627776 : Int) = (342638236783 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) = N3.frac (342638236783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P05AtanValue.lo = N3.frac (905666060401) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082P05AtanValue.hi = N3.frac (905666060403) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((171319118391 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-378436695497 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) - (1 : Rat)) = N3.frac (-378436695497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3159057746590047174637 : Int) * (-378436695497 : Int) * (1733372924180013030459540766720000 : Int) = (-1195503374503736672718967550509589 : Int) * 3152986981476739002500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1195503374503736672718967550509589) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (905666060401 : Int) * (10833580776125081440372129792 : Int) = (8280868016888792907966484375 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.lo) = N3.frac (8280868016888792907966484375) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1733372924180013030459540766720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1195503374503736672718967550509589 : Int) * 10833580776125081440372129792 + (8280868016888792907966484375 : Int) * 1733372924180013030459540766720000) * (1733372924180013030459540766720000 : Int) = (129435508198470192555669949490411 : Int) * 1733372924180013030459540766720000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.lo)) = N3.frac (129435508198470192555669949490411) (1733372924180013030459540766720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((342638236783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-756873390993 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) - (1 : Rat)) = N3.frac (-756873390993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3159057746590047174637 : Int) * (-756873390993 : Int) * (3466745848360026060919081533440000 : Int) = (-2391006749004314287691345053844541 : Int) * 3152986981476739002500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2391006749004314287691345053844541) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (905666060403 : Int) * (10833580776125081440372129792 : Int) = (8280868016907079710086953125 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.hi) = N3.frac (8280868016907079710086953125) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2391006749004314287691345053844541 : Int) * 10833580776125081440372129792 + (8280868016907079710086953125 : Int) * 3466745848360026060919081533440000) * (3466745848360026060919081533440000 : Int) = (258871016405951219536479946155459 : Int) * 3466745848360026060919081533440000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.hi)) = N3.frac (258871016405951219536479946155459) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1733372924180013030459540766720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (82103420635 : Int) * 1733372924180013030459540766720000 ≤ (129435508198470192555669949490411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42182390300080743466931046055936 rfl
  have hInt80 : (129435508198470192555669949490411 : Int) * 1099511627776 < ((82103420635 : Int)+1) * 1733372924180013030459540766720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1691190533879932286992609720664063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.lo))) = N3.frac (82103420635) 1099511627776 := root129_rdn_cert (82103420635 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3466745848360026060919081533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((82103420638 : Int)-1) * 3466745848360026060919081533440000 < (258871016405951219536479946155459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3058390310285859850846256637149183 rfl
  have hInt84 : (258871016405951219536479946155459 : Int) * 1099511627776 ≤ (82103420638 : Int) * 3466745848360026060919081533440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408355538074166210072824896290816 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.hi))) = N3.frac (82103420638) 1099511627776 := root129_rup_cert (82103420638 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P05.g.lo = N3.frac (82103420635) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (82103420635 : Int) * 1099511627776 = (82103420635 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.lo))) = q11EdgeS004G030082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P05.g.hi = N3.frac (41051710319) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (82103420638 : Int) * 549755813888 = (41051710319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P05AtanValue.hi))) = q11EdgeS004G030082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P05.l.lo = N3.frac (171319118391) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (171319118391 : Int) * 549755813888 = (171319118391 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.lo) = q11EdgeS004G030082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P05.l.hi = N3.frac (342638236783) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (342638236783 : Int) * 1099511627776 = (342638236783 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P05LogValue.hi) = q11EdgeS004G030082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P05.a.lo = N3.frac (905666060401) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (905666060401 : Int) * 1099511627776 = (905666060401 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082P05AtanValue.lo = q11EdgeS004G030082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P05.a.hi = N3.frac (905666060403) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (905666060403 : Int) * 1099511627776 = (905666060403 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082P05AtanValue.hi = q11EdgeS004G030082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P05_exact : edge (q11EdgeS004G030082X - pinnedEdge 5) q11EdgeS004G030082Y = q11EdgeS004G030082P05 := by
  rw [q11EdgeS004G030082P05U_exact]
  exact q11EdgeS004G030082P05AtU_exact

end Li2Lean.P0.Q11Data
end
