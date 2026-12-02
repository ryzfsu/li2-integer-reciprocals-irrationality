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
def q11EdgeS004G030082F04U : Rat := ((40212725544055038626149 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082F04LogArgument : Rat := ((1651306585977118272301402646550480369386570201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082F04AtanArgument : Rat := ((40212725544055038626149 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082F04U_exact : q11EdgeS004G030082X + frequencyEdge 4 = q11EdgeS004G030082F04U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 2 + (9 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (40212725544055038626149 : Int) * 6305973962953478005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G030082X + frequencyEdge 4) = N3.frac (40212725544055038626149) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082F04U = N3.frac (40212725544055038626149) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40212725544055038626149 : Int) * 6305973962953478005000 = (40212725544055038626149 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X + frequencyEdge 4) = q11EdgeS004G030082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082F04LogArgument_exact : q11EdgeS004G030082F04U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082F04LogArgument := by
  have hBridge1 : q11EdgeS004G030082F04U = N3.frac (40212725544055038626149) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40212725544055038626149 : Int) * (40212725544055038626149 : Int) * (39765307621447192390648531926018780025000000 : Int) = (1617063295681496602271300146550480369386570201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082F04U * q11EdgeS004G030082F04U) = N3.frac (1617063295681496602271300146550480369386570201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04U ^ 2) = (q11EdgeS004G030082F04U * q11EdgeS004G030082F04U) := pow_two q11EdgeS004G030082F04U
  have hBridge8 : (q11EdgeS004G030082F04U ^ 2) = N3.frac (1617063295681496602271300146550480369386570201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1617063295681496602271300146550480369386570201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (1651306585977118272301402646550480369386570201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082F04U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (1651306585977118272301402646550480369386570201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082F04LogArgument = N3.frac (1651306585977118272301402646550480369386570201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1651306585977118272301402646550480369386570201 : Int) * 39765307621447192390648531926018780025000000 = (1651306585977118272301402646550480369386570201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082F04U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082F04AtanArgument_exact : q11EdgeS004G030082F04U / q11EdgeS004G030082Y = q11EdgeS004G030082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G030082F04U = N3.frac (40212725544055038626149) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40212725544055038626149 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (40212725544055038626149 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082F04U / q11EdgeS004G030082Y) = N3.frac (40212725544055038626149) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082F04AtanArgument = N3.frac (40212725544055038626149) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40212725544055038626149 : Int) * 5851776678550000000000 = (40212725544055038626149 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082F04U / q11EdgeS004G030082Y) = q11EdgeS004G030082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082F04LogK : Int := 5
def q11EdgeS004G030082F04LogDown : Rat := ((1426833228593 : Rat) / 1099511627776)
def q11EdgeS004G030082F04LogUp : Rat := ((713416614297 : Rat) / 549755813888)
def q11EdgeS004G030082F04LogY : Rat := ((327321600817 : Rat) / 2526344856369)
theorem q11EdgeS004G030082F04LogK_exact : logRed q11EdgeS004G030082F04LogArgument = q11EdgeS004G030082F04LogK := by
  have hBridge1 : q11EdgeS004G030082F04LogArgument = N3.frac (1651306585977118272301402646550480369386570201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5105775645827317813068554113486849716530199 : Int) * 1651306585977118272301402646550480369386570201 + (212024034385412476942887985868178655819205722 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082F04LogArgument.num = (1651306585977118272301402646550480369386570201 : Int) ∧ q11EdgeS004G030082F04LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-5105775645827317813068554113486849716530199) (212024034385412476942887985868178655819205722) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1651306585977118272301402646550480369386570201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1651306585977118272301402646550480369386570201 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1651306585977118272301402646550480369386570201 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2544979687772620313001506043265201921600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1651306585977118272301402646550480369386570201 : Int) * 1 * (2544979687772620313001506043265201921600000000 : Int) = (1651306585977118272301402646550480369386570201 : Int) * 39765307621447192390648531926018780025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082F04LogArgument / pow2z (6 : Int)) = N3.frac (1651306585977118272301402646550480369386570201) (2544979687772620313001506043265201921600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2544979687772620313001506043265201921600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2544979687772620313001506043265201921599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1651306585977118272301402646550480369386570201 : Int) * 3 ≤ (4 : Int) * 2544979687772620313001506043265201921600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5225998993159126435101816233409366578240289397 rfl
  have hBridge42 : (q11EdgeS004G030082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2544979687772620313001506043265201921600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2544979687772620313001506043265201921599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1651306585977118272301402646550480369386570201 : Int) * 3 < (2 : Int) * 2544979687772620313001506043265201921600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136039617613885809098804146878962735040289396 rfl
  have hBridge46 : (q11EdgeS004G030082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G030082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1651306585977118272301402646550480369386570201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G030082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G030082F04LogDown_exact : rdn (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK) = q11EdgeS004G030082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogArgument = N3.frac (1651306585977118272301402646550480369386570201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272489843886310156500753021632600960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1651306585977118272301402646550480369386570201 : Int) * 1 * (1272489843886310156500753021632600960800000000 : Int) = (1651306585977118272301402646550480369386570201 : Int) * 39765307621447192390648531926018780025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK) = N3.frac (1651306585977118272301402646550480369386570201) (1272489843886310156500753021632600960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1272489843886310156500753021632600960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1426833228593 : Int) * 1272489843886310156500753021632600960800000000 ≤ (1651306585977118272301402646550480369386570201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 824144034051496504968661536663728140805502976 rfl
  have hInt18 : (1651306585977118272301402646550480369386570201 : Int) * 1099511627776 < ((1426833228593 : Int)+1) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448345809834813651532091484968872819994497023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK)) = N3.frac (1426833228593) 1099511627776 := root129_rdn_cert (1426833228593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F04LogDown = N3.frac (1426833228593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426833228593 : Int) * 1099511627776 = (1426833228593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK)) = q11EdgeS004G030082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F04LogUp_exact : rup (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK) = q11EdgeS004G030082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogArgument = N3.frac (1651306585977118272301402646550480369386570201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272489843886310156500753021632600960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1651306585977118272301402646550480369386570201 : Int) * 1 * (1272489843886310156500753021632600960800000000 : Int) = (1651306585977118272301402646550480369386570201 : Int) * 39765307621447192390648531926018780025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK) = N3.frac (1651306585977118272301402646550480369386570201) (1272489843886310156500753021632600960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1272489843886310156500753021632600960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1426833228594 : Int)-1) * 1272489843886310156500753021632600960800000000 < (1651306585977118272301402646550480369386570201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824144034051496504968661536663728140805502975 rfl
  have hInt18 : (1651306585977118272301402646550480369386570201 : Int) * 1099511627776 ≤ (1426833228594 : Int) * 1272489843886310156500753021632600960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448345809834813651532091484968872819994497024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK)) = N3.frac (1426833228594) 1099511627776 := root129_rup_cert (1426833228594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F04LogUp = N3.frac (713416614297) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426833228594 : Int) * 549755813888 = (713416614297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082F04LogArgument / pow2z q11EdgeS004G030082F04LogK)) = q11EdgeS004G030082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F04LogY_exact : logCoordinate q11EdgeS004G030082F04LogDown = q11EdgeS004G030082F04LogY := by
  have hBridge1 : q11EdgeS004G030082F04LogDown = N3.frac (1426833228593) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1426833228593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (327321600817 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082F04LogDown - (1 : Rat)) = N3.frac (327321600817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1426833228593 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2526344856369 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082F04LogDown + (1 : Rat)) = N3.frac (2526344856369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327321600817 : Int) * 1099511627776 * (2526344856369 : Int) = (327321600817 : Int) * 1099511627776 * (2526344856369 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082F04LogDown - (1 : Rat)) / (q11EdgeS004G030082F04LogDown + (1 : Rat))) = N3.frac (327321600817) (2526344856369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082F04LogDown = ((q11EdgeS004G030082F04LogDown - (1 : Rat)) / (q11EdgeS004G030082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082F04LogDown = N3.frac (327321600817) (2526344856369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt23 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327321600817 : Int) * 2526344856369 = (327321600817 : Int) * 2526344856369 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082F04LogDown = q11EdgeS004G030082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082F04LogH0 : Rat := ((4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092 : Rat) / 4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385)
def q11EdgeS004G030082F04LogH1 : Rat := ((215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163 : Rat) / 638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785)
def q11EdgeS004G030082F04LogH2 : Rat := ((20262407546238367931364811130255755624967247413198179454345532402068955017312 : Rat) / 100095955332249759398879284757346738649157717997861793937826609649459816033185)
def q11EdgeS004G030082F04LogH3 : Rat := ((454018616615743573091202501278503379269382966468215 : Rat) / 3136615311157851399971456020094100957290593382011917)
def q11EdgeS004G030082F04LogH4 : Rat := ((7907872948841751899345908 : Rat) / 70206601666323135638505771)
def q11EdgeS004G030082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F04LogP1 : Rat := ((107139430361403495067489 : Rat) / 6382418333302103239864161)
def q11EdgeS004G030082F04LogP2 : Rat := ((11478857538166029053689652229536545952664765121 : Rat) / 40735263781270797402226701559663648795981732233921)
def q11EdgeS004G030082F04LogP3 : Rat := ((1229838257838810831850744143439044793430820792988163657882890228251169 : Rat) / 259989494369479894542543596772329191296513553241199464773575609479116405281)
def q11EdgeS004G030082F04LogP4 : Rat := ((131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641 : Rat) / 1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241)
def q11EdgeS004G030082F04LogP5 : Rat := ((14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449 : Rat) / 10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801)
def q11EdgeS004G030082F04LogP6 : Rat := ((1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561 : Rat) / 67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961)
theorem q11EdgeS004G030082F04LogH6_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 6 0 = q11EdgeS004G030082F04LogH6 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082F04LogH5_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 5 1 = q11EdgeS004G030082F04LogH5 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107139430361403495067489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6382418333302103239864161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH6)) = q11EdgeS004G030082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 5 0 q11EdgeS004G030082F04LogH6 q11EdgeS004G030082F04LogH5 q11EdgeS004G030082F04LogH6_exact hBridge32
theorem q11EdgeS004G030082F04LogH4_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 4 2 = q11EdgeS004G030082F04LogH4 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH4 = N3.frac (7907872948841751899345908) (70206601666323135638505771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70206601666323135638505771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107139430361403495067489 : Int) * (1 : Int) * (70206601666323135638505771 : Int) = (107139430361403495067489 : Int) * 6382418333302103239864161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH5) = N3.frac (107139430361403495067489) (70206601666323135638505771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70206601666323135638505771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70206601666323135638505771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70206601666323135638505771 + (107139430361403495067489 : Int) * 9) * (70206601666323135638505771 : Int) = (7907872948841751899345908 : Int) * 9 * 70206601666323135638505771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH5)) = N3.frac (7907872948841751899345908) (70206601666323135638505771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70206601666323135638505771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70206601666323135638505771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7907872948841751899345908 : Int) * 70206601666323135638505771 = (7907872948841751899345908 : Int) * 70206601666323135638505771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH5)) = q11EdgeS004G030082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 4 1 q11EdgeS004G030082F04LogH5 q11EdgeS004G030082F04LogH4 q11EdgeS004G030082F04LogH5_exact hBridge32
theorem q11EdgeS004G030082F04LogH3_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 3 3 = q11EdgeS004G030082F04LogH3 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH3 = N3.frac (454018616615743573091202501278503379269382966468215) (3136615311157851399971456020094100957290593382011917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F04LogH4 = N3.frac (7907872948841751899345908) (70206601666323135638505771) := rfl
  have hInt19 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70206601666323135638505771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (448087901593978771424493717156300136755799054573131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107139430361403495067489 : Int) * (7907872948841751899345908 : Int) * (448087901593978771424493717156300136755799054573131 : Int) = (847245003109257380958397731743320359083415985012 : Int) * 6382418333302103239864161 * 70206601666323135638505771 := rfl
  have hBridge23 : ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH4) = N3.frac (847245003109257380958397731743320359083415985012) (448087901593978771424493717156300136755799054573131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (448087901593978771424493717156300136755799054573131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3136615311157851399971456020094100957290593382011917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 448087901593978771424493717156300136755799054573131 + (847245003109257380958397731743320359083415985012 : Int) * 7) * (3136615311157851399971456020094100957290593382011917 : Int) = (454018616615743573091202501278503379269382966468215 : Int) * 7 * 448087901593978771424493717156300136755799054573131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH4)) = N3.frac (454018616615743573091202501278503379269382966468215) (3136615311157851399971456020094100957290593382011917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3136615311157851399971456020094100957290593382011917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3136615311157851399971456020094100957290593382011917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454018616615743573091202501278503379269382966468215 : Int) * 3136615311157851399971456020094100957290593382011917 = (454018616615743573091202501278503379269382966468215 : Int) * 3136615311157851399971456020094100957290593382011917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH4)) = q11EdgeS004G030082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 3 2 q11EdgeS004G030082F04LogH4 q11EdgeS004G030082F04LogH3 q11EdgeS004G030082F04LogH4_exact hBridge32
theorem q11EdgeS004G030082F04LogH2_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 2 4 = q11EdgeS004G030082F04LogH2 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH2 = N3.frac (20262407546238367931364811130255755624967247413198179454345532402068955017312) (100095955332249759398879284757346738649157717997861793937826609649459816033185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F04LogH3 = N3.frac (454018616615743573091202501278503379269382966468215) (3136615311157851399971456020094100957290593382011917) := rfl
  have hInt19 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3136615311157851399971456020094100957290593382011917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20019191066449951879775856951469347729831543599572358787565321929891963206637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107139430361403495067489 : Int) * (454018616615743573091202501278503379269382966468215 : Int) * (20019191066449951879775856951469347729831543599572358787565321929891963206637 : Int) = (48643295957683210317790835757281579027140762725164133356042094435398362135 : Int) * 6382418333302103239864161 * 3136615311157851399971456020094100957290593382011917 := rfl
  have hBridge23 : ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH3) = N3.frac (48643295957683210317790835757281579027140762725164133356042094435398362135) (20019191066449951879775856951469347729831543599572358787565321929891963206637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20019191066449951879775856951469347729831543599572358787565321929891963206637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100095955332249759398879284757346738649157717997861793937826609649459816033185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20019191066449951879775856951469347729831543599572358787565321929891963206637 + (48643295957683210317790835757281579027140762725164133356042094435398362135 : Int) * 5) * (100095955332249759398879284757346738649157717997861793937826609649459816033185 : Int) = (20262407546238367931364811130255755624967247413198179454345532402068955017312 : Int) * 5 * 20019191066449951879775856951469347729831543599572358787565321929891963206637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH3)) = N3.frac (20262407546238367931364811130255755624967247413198179454345532402068955017312) (100095955332249759398879284757346738649157717997861793937826609649459816033185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100095955332249759398879284757346738649157717997861793937826609649459816033185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100095955332249759398879284757346738649157717997861793937826609649459816033185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20262407546238367931364811130255755624967247413198179454345532402068955017312 : Int) * 100095955332249759398879284757346738649157717997861793937826609649459816033185 = (20262407546238367931364811130255755624967247413198179454345532402068955017312 : Int) * 100095955332249759398879284757346738649157717997861793937826609649459816033185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH3)) = q11EdgeS004G030082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 2 3 q11EdgeS004G030082F04LogH3 q11EdgeS004G030082F04LogH2 q11EdgeS004G030082F04LogH3_exact hBridge32
theorem q11EdgeS004G030082F04LogH1_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 1 5 = q11EdgeS004G030082F04LogH1 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH1 = N3.frac (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163) (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F04LogH2 = N3.frac (20262407546238367931364811130255755624967247413198179454345532402068955017312) (100095955332249759398879284757346738649157717997861793937826609649459816033185) := rfl
  have hInt19 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100095955332249759398879284757346738649157717997861793937826609649459816033185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107139430361403495067489 : Int) * (20262407546238367931364811130255755624967247413198179454345532402068955017312 : Int) * (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) = (2170902802254582289989114882932501487687494721617930590809237107711198942188239022697574010603369568 : Int) * 6382418333302103239864161 * 100095955332249759398879284757346738649157717997861793937826609649459816033185 := rfl
  have hBridge23 : ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH2) = N3.frac (2170902802254582289989114882932501487687494721617930590809237107711198942188239022697574010603369568) (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 + (2170902802254582289989114882932501487687494721617930590809237107711198942188239022697574010603369568 : Int) * 3) * (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) = (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163 : Int) * 3 * 638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH2)) = N3.frac (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163) (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163 : Int) * 638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 = (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163 : Int) * 638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH2)) = q11EdgeS004G030082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 1 4 q11EdgeS004G030082F04LogH2 q11EdgeS004G030082F04LogH1 q11EdgeS004G030082F04LogH2_exact hBridge32
theorem q11EdgeS004G030082F04LogH0_exact : hsum (q11EdgeS004G030082F04LogY ^ 2) 0 6 = q11EdgeS004G030082F04LogH0 := by
  have hBridge1 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt2 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge6 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge8 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F04LogH0 = N3.frac (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092) (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F04LogH1 = N3.frac (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163) (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785) := rfl
  have hInt19 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107139430361403495067489 : Int) * (215122322936234343265128181888419731627433019636680502149425984230266286443389547764651295367026097163 : Int) * (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) = (23048083137410033260042316532152169797406972991636646535307065515037212031957214366491057548777149636177527633943008956433707 : Int) * 6382418333302103239864161 * 638854260401939282925417201016461690419236574745187714675850241367665262503603926225861164069268182785 := rfl
  have hBridge23 : ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH1) = N3.frac (23048083137410033260042316532152169797406972991636646535307065515037212031957214366491057548777149636177527633943008956433707) (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 + (23048083137410033260042316532152169797406972991636646535307065515037212031957214366491057548777149636177527633943008956433707 : Int) * 1) * (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) = (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092 : Int) * 1 * 4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH1)) = N3.frac (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092) (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092 : Int) * 4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 = (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092 : Int) * 4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F04LogY ^ 2) * q11EdgeS004G030082F04LogH1)) = q11EdgeS004G030082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 0 5 q11EdgeS004G030082F04LogH1 q11EdgeS004G030082F04LogH0 q11EdgeS004G030082F04LogH1_exact hBridge32
theorem q11EdgeS004G030082F04LogP0_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F04LogP0 := by
  have hBridge1 : q11EdgeS004G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082F04LogP1_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F04LogP1 := by
  have hBridge1 : q11EdgeS004G030082F04LogP1 = N3.frac (107139430361403495067489) (6382418333302103239864161) := rfl
  have hBridge2 : q11EdgeS004G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt4 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge8 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge10 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107139430361403495067489 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 1 * 6382418333302103239864161 := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogP0 * (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107139430361403495067489 : Int) * 6382418333302103239864161 = (107139430361403495067489 : Int) * 6382418333302103239864161 := rfl
  have hBridge19 : (q11EdgeS004G030082F04LogP0 * (q11EdgeS004G030082F04LogY ^ 2)) = q11EdgeS004G030082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 0 q11EdgeS004G030082F04LogP0 q11EdgeS004G030082F04LogP1 q11EdgeS004G030082F04LogP0_exact hBridge19
theorem q11EdgeS004G030082F04LogP2_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F04LogP2 := by
  have hBridge1 : q11EdgeS004G030082F04LogP2 = N3.frac (11478857538166029053689652229536545952664765121) (40735263781270797402226701559663648795981732233921) := rfl
  have hBridge2 : q11EdgeS004G030082F04LogP1 = N3.frac (107139430361403495067489) (6382418333302103239864161) := rfl
  have hBridge3 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt4 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge8 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge10 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge9.trans hBridge8
  have hInt11 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40735263781270797402226701559663648795981732233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107139430361403495067489 : Int) * (107139430361403495067489 : Int) * (40735263781270797402226701559663648795981732233921 : Int) = (11478857538166029053689652229536545952664765121 : Int) * 6382418333302103239864161 * 6382418333302103239864161 := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogP1 * (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (11478857538166029053689652229536545952664765121) (40735263781270797402226701559663648795981732233921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40735263781270797402226701559663648795981732233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40735263781270797402226701559663648795981732233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11478857538166029053689652229536545952664765121 : Int) * 40735263781270797402226701559663648795981732233921 = (11478857538166029053689652229536545952664765121 : Int) * 40735263781270797402226701559663648795981732233921 := rfl
  have hBridge19 : (q11EdgeS004G030082F04LogP1 * (q11EdgeS004G030082F04LogY ^ 2)) = q11EdgeS004G030082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 1 q11EdgeS004G030082F04LogP1 q11EdgeS004G030082F04LogP2 q11EdgeS004G030082F04LogP1_exact hBridge19
theorem q11EdgeS004G030082F04LogP3_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F04LogP3 := by
  have hBridge1 : q11EdgeS004G030082F04LogP3 = N3.frac (1229838257838810831850744143439044793430820792988163657882890228251169) (259989494369479894542543596772329191296513553241199464773575609479116405281) := rfl
  have hBridge2 : q11EdgeS004G030082F04LogP2 = N3.frac (11478857538166029053689652229536545952664765121) (40735263781270797402226701559663648795981732233921) := rfl
  have hBridge3 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt4 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge8 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge10 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge9.trans hBridge8
  have hInt11 : (40735263781270797402226701559663648795981732233921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (259989494369479894542543596772329191296513553241199464773575609479116405281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11478857538166029053689652229536545952664765121 : Int) * (107139430361403495067489 : Int) * (259989494369479894542543596772329191296513553241199464773575609479116405281 : Int) = (1229838257838810831850744143439044793430820792988163657882890228251169 : Int) * 40735263781270797402226701559663648795981732233921 * 6382418333302103239864161 := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogP2 * (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (1229838257838810831850744143439044793430820792988163657882890228251169) (259989494369479894542543596772329191296513553241199464773575609479116405281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (259989494369479894542543596772329191296513553241199464773575609479116405281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (259989494369479894542543596772329191296513553241199464773575609479116405281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1229838257838810831850744143439044793430820792988163657882890228251169 : Int) * 259989494369479894542543596772329191296513553241199464773575609479116405281 = (1229838257838810831850744143439044793430820792988163657882890228251169 : Int) * 259989494369479894542543596772329191296513553241199464773575609479116405281 := rfl
  have hBridge19 : (q11EdgeS004G030082F04LogP2 * (q11EdgeS004G030082F04LogY ^ 2)) = q11EdgeS004G030082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 2 q11EdgeS004G030082F04LogP2 q11EdgeS004G030082F04LogP3 q11EdgeS004G030082F04LogP2_exact hBridge19
theorem q11EdgeS004G030082F04LogP4_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F04LogP4 := by
  have hBridge1 : q11EdgeS004G030082F04LogP4 = N3.frac (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641) (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241) := rfl
  have hBridge2 : q11EdgeS004G030082F04LogP3 = N3.frac (1229838257838810831850744143439044793430820792988163657882890228251169) (259989494369479894542543596772329191296513553241199464773575609479116405281) := rfl
  have hBridge3 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt4 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge8 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge10 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge9.trans hBridge8
  have hInt11 : (259989494369479894542543596772329191296513553241199464773575609479116405281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1229838257838810831850744143439044793430820792988163657882890228251169 : Int) * (107139430361403495067489 : Int) * (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 : Int) = (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641 : Int) * 259989494369479894542543596772329191296513553241199464773575609479116405281 * 6382418333302103239864161 := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogP3 * (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641) (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641 : Int) * 1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 = (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641 : Int) * 1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 := rfl
  have hBridge19 : (q11EdgeS004G030082F04LogP3 * (q11EdgeS004G030082F04LogY ^ 2)) = q11EdgeS004G030082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 3 q11EdgeS004G030082F04LogP3 q11EdgeS004G030082F04LogP4 q11EdgeS004G030082F04LogP3_exact hBridge19
theorem q11EdgeS004G030082F04LogP5_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F04LogP5 := by
  have hBridge1 : q11EdgeS004G030082F04LogP5 = N3.frac (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449) (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801) := rfl
  have hBridge2 : q11EdgeS004G030082F04LogP4 = N3.frac (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641) (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241) := rfl
  have hBridge3 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt4 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge8 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge10 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge9.trans hBridge8
  have hInt11 : (1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131764170381511069152972508061897254933072863496909220420734369896239149791848593050098144641 : Int) * (107139430361403495067489 : Int) * (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 : Int) = (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449 : Int) * 1659361715329712423182901820821978416673341752584903155002208419136792889619750457729509517063034241 * 6382418333302103239864161 := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogP4 * (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449) (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449 : Int) * 10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 = (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449 : Int) * 10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 := rfl
  have hBridge19 : (q11EdgeS004G030082F04LogP4 * (q11EdgeS004G030082F04LogY ^ 2)) = q11EdgeS004G030082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 4 q11EdgeS004G030082F04LogP4 q11EdgeS004G030082F04LogP5 q11EdgeS004G030082F04LogP4_exact hBridge19
theorem q11EdgeS004G030082F04LogP6_exact : (q11EdgeS004G030082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F04LogP6 := by
  have hBridge1 : q11EdgeS004G030082F04LogP6 = N3.frac (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561) (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961) := rfl
  have hBridge2 : q11EdgeS004G030082F04LogP5 = N3.frac (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449) (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801) := rfl
  have hBridge3 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hInt4 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge8 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge10 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge9.trans hBridge8
  have hInt11 : (10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14117138156718010188286273187370831210644420603834568433240909014413899776481834886219364680334543892630993978676449 : Int) * (107139430361403495067489 : Int) * (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 : Int) = (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561 : Int) * 10590740633499982259648064548616409122725726216520685874456323217668623684437298866013929268739596642653199338148715331736801 * 6382418333302103239864161 := rfl
  have hBridge15 : (q11EdgeS004G030082F04LogP5 * (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561) (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561 : Int) * 67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 = (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561 : Int) * 67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 := rfl
  have hBridge19 : (q11EdgeS004G030082F04LogP5 * (q11EdgeS004G030082F04LogY ^ 2)) = q11EdgeS004G030082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04LogY ^ 2) 5 q11EdgeS004G030082F04LogP5 q11EdgeS004G030082F04LogP6 q11EdgeS004G030082F04LogP5_exact hBridge19
def q11EdgeS004G030082F04LogPositive : QI := ⟨((2048570075331 : Rat) / 549755813888), ((4097140150677 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082F04LogPositive_exact : logPos q11EdgeS004G030082F04LogArgument q11EdgeS004G030082F04LogK = q11EdgeS004G030082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082F04LogArgument q11EdgeS004G030082F04LogK q11EdgeS004G030082F04LogDown q11EdgeS004G030082F04LogUp q11EdgeS004G030082F04LogY q11EdgeS004G030082F04LogH0 q11EdgeS004G030082F04LogP6 q11EdgeS004G030082F04LogPositive
    q11EdgeS004G030082F04LogDown_exact q11EdgeS004G030082F04LogUp_exact q11EdgeS004G030082F04LogY_exact q11EdgeS004G030082F04LogH0_exact q11EdgeS004G030082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F04LogDown = N3.frac (1426833228593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082F04LogUp = N3.frac (713416614297) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082F04LogY = N3.frac (327321600817) (2526344856369) := rfl
  have hBridge7 : q11EdgeS004G030082F04LogH0 = N3.frac (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092) (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385) := rfl
  have hBridge8 : q11EdgeS004G030082F04LogP6 = N3.frac (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561) (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1426833228593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1426833228592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2526344856369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2526344856368 rfl
  have hInt15 : (0 : Int) * 2526344856369 ≤ (327321600817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327321600817 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G030082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327321600817 : Int) * (4100483227034903203224547167749469682046811566352100708200991504317457330540317277781853826013521857057659272821198411675102092 : Int) * (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) = (1342176733996322568812099855257679851530370367029120816879147939379807100391548154922640061244642171740131682650778803921872199255345609164 : Int) * 2526344856369 * 4077435143897493169964504851217317512249404593360464061665684438802420118508360063415362768464744707421481745187255402718668385 := rfl
  have hBridge21 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0) = N3.frac (1342176733996322568812099855257679851530370367029120816879147939379807100391548154922640061244642171740131682650778803921872199255345609164) (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1342176733996322568812099855257679851530370367029120816879147939379807100391548154922640061244642171740131682650778803921872199255345609164 : Int) * (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) = (2684353467992645137624199710515359703060740734058241633758295878759614200783096309845280122489284343480263365301557607843744398510691218328 : Int) * 1 * 10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) = N3.frac (2684353467992645137624199710515359703060740734058241633758295878759614200783096309845280122489284343480263365301557607843744398510691218328) (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (170767111329646479417991760302787251716486967166061918186632801803489400758777497969585866465033592431370944202916528477053644059679085097873488401807109424842609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327321600817 : Int) * (1512502140444001352495682134670203034572513707899536312284428780208296889906575659337691200720763528754986530147670902271467295416149866561 : Int) * (170767111329646479417991760302787251716486967166061918186632801803489400758777497969585866465033592431370944202916528477053644059679085097873488401807109424842609 : Int) = (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * 2526344856369 * 67594537182497817787093934866724936839210943207981848121406074518391308356475267043291770189769741091651625941006162661754349991833312067387444688961 := rfl
  have hBridge31 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) = N3.frac (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337) (170767111329646479417991760302787251716486967166061918186632801803489400758777497969585866465033592431370944202916528477053644059679085097873488401807109424842609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2526344856369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (327321600817 : Int) * (327321600817 : Int) * (6382418333302103239864161 : Int) = (107139430361403495067489 : Int) * 2526344856369 * 2526344856369 := rfl
  have hBridge36 : (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) = N3.frac (107139430361403495067489) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G030082F04LogY ^ 2) = (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogY) := pow_two q11EdgeS004G030082F04LogY
  have hBridge38 : (q11EdgeS004G030082F04LogY ^ 2) = N3.frac (107139430361403495067489) (6382418333302103239864161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6382418333302103239864161 - (107139430361403495067489 : Int) * 1) * (6382418333302103239864161 : Int) = (6275278902940699744796672 : Int) * 1 * 6382418333302103239864161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2)) = N3.frac (6275278902940699744796672) (6382418333302103239864161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (170767111329646479417991760302787251716486967166061918186632801803489400758777497969585866465033592431370944202916528477053644059679085097873488401807109424842609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6382418333302103239864161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (167900503395651206275625126233656328243306279085436966508905052347278480226411427981040500528569452315554474999053522787742888163248551777797701652920685840826368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6275278902940699744796672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * 6382418333302103239864161 * (167900503395651206275625126233656328243306279085436966508905052347278480226411427981040500528569452315554474999053522787742888163248551777797701652920685840826368 : Int) = (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * 170767111329646479417991760302787251716486967166061918186632801803489400758777497969585866465033592431370944202916528477053644059679085097873488401807109424842609 * (6275278902940699744796672 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))) = N3.frac (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337) (167900503395651206275625126233656328243306279085436966508905052347278480226411427981040500528569452315554474999053522787742888163248551777797701652920685840826368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167900503395651206275625126233656328243306279085436966508905052347278480226411427981040500528569452315554474999053522787742888163248551777797701652920685840826368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * (83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 : Int) = (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * 1 * 167900503395651206275625126233656328243306279085436966508905052347278480226411427981040500528569452315554474999053522787742888163248551777797701652920685840826368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2)))) = N3.frac (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337) (83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G030082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G030082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G030082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G030082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((713416614297 : Int) * 1099511627776 - (1426833228593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G030082F04LogUp - q11EdgeS004G030082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1426833228593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1426833228593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1426833228593 : Int) = (1 : Int) * 1099511627776 * (1426833228593 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G030082F04LogUp - q11EdgeS004G030082F04LogDown) / q11EdgeS004G030082F04LogDown) = N3.frac (1) (1426833228593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10773615634554285736019278933326281062278819574648872017654740858950369147861399962116765450583206523581412145772601045546835323808448739075352522729077341453025280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2684353467992645137624199710515359703060740734058241633758295878759614200783096309845280122489284343480263365301557607843744398510691218328 : Int) * 83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 - (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * 10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065) * (10773615634554285736019278933326281062278819574648872017654740858950369147861399962116765450583206523581412145772601045546835323808448739075352522729077341453025280 : Int) = (2807511114224790247794472011318397414706263136257995919938575008159212642462885074286414729803735715966998214933077072660918496023633957972469772642001826535490821 : Int) * 10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 * 83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) = N3.frac (2807511114224790247794472011318397414706263136257995919938575008159212642462885074286414729803735715966998214933077072660918496023633957972469772642001826535490821) (10773615634554285736019278933326281062278819574648872017654740858950369147861399962116765450583206523581412145772601045546835323808448739075352522729077341453025280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G030082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10773615634554285736019278933326281062278819574648872017654740858950369147861399962116765450583206523581412145772601045546835323808448739075352522729077341453025280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (205490410510144915314088419596219655271126166813828888276190583399779684979656218759856518756546144935253374972774525557457643963021254331118631796437784985600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2807511114224790247794472011318397414706263136257995919938575008159212642462885074286414729803735715966998214933077072660918496023633957972469772642001826535490821 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10773615634554285736019278933326281062278819574648872017654740858950369147861399962116765450583206523581412145772601045546835323808448739075352522729077341453025280) * (205490410510144915314088419596219655271126166813828888276190583399779684979656218759856518756546144935253374972774525557457643963021254331118631796437784985600000000000000000000 : Int) = (765724518239289026682396921526998896154960150869740046220616132040003358863222716884255216061800995720051572055573413989302173881202727376384504242351340804581115410189476087601 : Int) * 10773615634554285736019278933326281062278819574648872017654740858950369147861399962116765450583206523581412145772601045546835323808448739075352522729077341453025280 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogK : Rat) * L2.lo)) = N3.frac (765724518239289026682396921526998896154960150869740046220616132040003358863222716884255216061800995720051572055573413989302173881202727376384504242351340804581115410189476087601) (205490410510144915314088419596219655271126166813828888276190583399779684979656218759856518756546144935253374972774525557457643963021254331118631796437784985600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2684353467992645137624199710515359703060740734058241633758295878759614200783096309845280122489284343480263365301557607843744398510691218328 : Int) * 83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 + (495074621849269481843799774400638633626686382137352564348960050560206384709422754389140337804735182442592002019207871135587436639075620517527458580337 : Int) * 10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065) * (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 : Int) = (8422533343055578202207353534974918070407281156666536274061486499026337166320014139085499710290845208010640735280027059537545548845304200129497545724501622713331953 : Int) * 10301007302963625229333135513176817725289190445519010430911979912442378424662598862934820384885095670510976227890252207390613533217766194065 * 83950251697825603137812563116828164121653139542718483254452526173639240113205713990520250264284726157777237499526761393871444081624275888898850826460342920413184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) = N3.frac (8422533343055578202207353534974918070407281156666536274061486499026337166320014139085499710290845208010640735280027059537545548845304200129497545724501622713331953) (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1426833228593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8422533343055578202207353534974918070407281156666536274061486499026337166320014139085499710290845208010640735280027059537545548845304200129497545724501622713331953 : Int) * 1426833228593 + (1 : Int) * 32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840) * (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 : Int) = (8422533343078230356822181533304562264669415228574617008835666246634426674763431206000511223609589190158591132014837086805550451914966661376240747234739607634030833 : Int) * 32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 * 1426833228593 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogUp - q11EdgeS004G030082F04LogDown) / q11EdgeS004G030082F04LogDown)) = N3.frac (8422533343078230356822181533304562264669415228574617008835666246634426674763431206000511223609589190158591132014837086805550451914966661376240747234739607634030833) (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G030082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (616471231530434745942265258788658965813378500441486664828571750199339054938968656279569556269638434805760124918323576672372931889063762993355895389313354956800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8422533343078230356822181533304562264669415228574617008835666246634426674763431206000511223609589190158591132014837086805550451914966661376240747234739607634030833 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840) * (616471231530434745942265258788658965813378500441486664828571750199339054938968656279569556269638434805760124918323576672372931889063762993355895389313354956800000000000000000000 : Int) = (2297173554725570090865679262007367009864395890761543355385369123578516123412017643603691905727370437143548346556398319030065414199429673430538132614708534039294353650935405193837 : Int) * 32320846903662857208057836799978843186836458723946616052964222576851107443584199886350296351749619570744236437317803136640505971425346217226057568187232024359075840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogUp - q11EdgeS004G030082F04LogDown) / q11EdgeS004G030082F04LogDown)) + ((q11EdgeS004G030082F04LogK : Rat) * L2.hi)) = N3.frac (2297173554725570090865679262007367009864395890761543355385369123578516123412017643603691905727370437143548346556398319030065414199429673430538132614708534039294353650935405193837) (616471231530434745942265258788658965813378500441486664828571750199339054938968656279569556269638434805760124918323576672372931889063762993355895389313354956800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (205490410510144915314088419596219655271126166813828888276190583399779684979656218759856518756546144935253374972774525557457643963021254331118631796437784985600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4097140150662 : Int) * 205490410510144915314088419596219655271126166813828888276190583399779684979656218759856518756546144935253374972774525557457643963021254331118631796437784985600000000000000000000 ≤ (765724518239289026682396921526998896154960150869740046220616132040003358863222716884255216061800995720051572055573413989302173881202727376384504242351340804581115410189476087601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142712595079477637837020240307857461180984545003667810950025957053907847904883541831091859552212222393878957809582130120145699351672967718090234930366222019948789662803480805376 rfl
  have hInt114 : (765724518239289026682396921526998896154960150869740046220616132040003358863222716884255216061800995720051572055573413989302173881202727376384504242351340804581115410189476087601 : Int) * 1099511627776 < ((4097140150662 : Int)+1) * 205490410510144915314088419596219655271126166813828888276190583399779684979656218759856518756546144935253374972774525557457643963021254331118631796437784985600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62777815430667277477068179288362194090141621810161077326164626345871837074772676928764659204333922541374417163192395437311944611348286613028396866071562965651210337196519194623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogK : Rat) * L2.lo))) = N3.frac (4097140150662) 1099511627776 := root129_rdn_cert (4097140150662 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (616471231530434745942265258788658965813378500441486664828571750199339054938968656279569556269638434805760124918323576672372931889063762993355895389313354956800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4097140150677 : Int)-1) * 616471231530434745942265258788658965813378500441486664828571750199339054938968656279569556269638434805760124918323576672372931889063762993355895389313354956800000000000000000000 < (2297173554725570090865679262007367009864395890761543355385369123578516123412017643603691905727370437143548346556398319030065414199429673430538132614708534039294353650935405193837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267090507624772351520165887239852682658408484584890518827716407151340065810256554487729355730693298206038823808108203751992897277354236573322493460615658348995869705844673216511 rfl
  have hInt118 : (2297173554725570090865679262007367009864395890761543355385369123578516123412017643603691905727370437143548346556398319030065414199429673430538132614708534039294353650935405193837 : Int) * 1099511627776 ≤ (4097140150677 : Int) * 616471231530434745942265258788658965813378500441486664828571750199339054938968656279569556269638434805760124918323576672372931889063762993355895389313354956800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349380723905662394422099371548806283154970015856596146000855343047998989128712101791840200538945136599721301110215372920380034611709526420033401928697696607804130294155326783488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogUp - q11EdgeS004G030082F04LogDown) / q11EdgeS004G030082F04LogDown)) + ((q11EdgeS004G030082F04LogK : Rat) * L2.hi))) = N3.frac (4097140150677) 1099511627776 := root129_rup_cert (4097140150677 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G030082F04LogPositive.lo = N3.frac (2048570075331) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G030082F04LogPositive.hi = N3.frac (4097140150677) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4097140150662 : Int) * 549755813888 = (2048570075331 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogK : Rat) * L2.lo))) = q11EdgeS004G030082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4097140150677 : Int) * 1099511627776 = (4097140150677 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082F04LogY * q11EdgeS004G030082F04LogP6) / ((1 : Rat) - (q11EdgeS004G030082F04LogY ^ 2))))) + ((q11EdgeS004G030082F04LogUp - q11EdgeS004G030082F04LogDown) / q11EdgeS004G030082F04LogDown)) + ((q11EdgeS004G030082F04LogK : Rat) * L2.hi))) = q11EdgeS004G030082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G030082F04LogValue : QI := ⟨((2048570075331 : Rat) / 549755813888), ((4097140150677 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082F04LogValue_exact : logI q11EdgeS004G030082F04LogArgument = q11EdgeS004G030082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082F04LogArgument q11EdgeS004G030082F04LogK q11EdgeS004G030082F04LogPositive q11EdgeS004G030082F04LogValue q11EdgeS004G030082F04LogK_exact q11EdgeS004G030082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F04LogArgument = N3.frac (1651306585977118272301402646550480369386570201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (1651306585977118272301402646550480369386570201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1651306585977118272301402646550480369386570200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F04LogPositive.lo = N3.frac (2048570075331) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G030082F04LogPositive.hi = N3.frac (4097140150677) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082F04LogValue.lo = N3.frac (2048570075331) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G030082F04LogValue.hi = N3.frac (4097140150677) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2048570075331 : Int) * 549755813888 = (2048570075331 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G030082F04LogPositive.lo = q11EdgeS004G030082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4097140150677 : Int) * 1099511627776 = (4097140150677 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082F04LogPositive.hi = q11EdgeS004G030082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082F04AtanMagnitude : Rat := ((40212725544055038626149 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082F04AtanReduced : Rat := ((5851776678550000000000 : Rat) / 40212725544055038626149)
def q11EdgeS004G030082F04AtanRatio : Rat := ((-16805618829855038626149 : Rat) / 166702678854770154504596)
def q11EdgeS004G030082F04AtanDown : Rat := ((-110843889507 : Rat) / 1099511627776)
def q11EdgeS004G030082F04AtanUp : Rat := ((-55421944753 : Rat) / 549755813888)
def q11EdgeS004G030082F04AtanIndex : Nat := 1
theorem q11EdgeS004G030082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082F04AtanArgument = q11EdgeS004G030082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082F04AtanArgument = N3.frac (40212725544055038626149) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (40212725544055038626149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40212725544055038626149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082F04AtanMagnitude = N3.frac (40212725544055038626149) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40212725544055038626149 : Int) * 5851776678550000000000 = (40212725544055038626149 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082F04AtanArgument = q11EdgeS004G030082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082F04AtanMagnitude = q11EdgeS004G030082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G030082F04AtanMagnitude = N3.frac (40212725544055038626149) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (40212725544055038626149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34360948865505038626148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (40212725544055038626149 : Int) = (5851776678550000000000 : Int) * 1 * (40212725544055038626149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082F04AtanMagnitude) = N3.frac (5851776678550000000000) (40212725544055038626149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082F04AtanReduced = N3.frac (5851776678550000000000) (40212725544055038626149) := rfl
  have hInt14 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 40212725544055038626149 = (5851776678550000000000 : Int) * 40212725544055038626149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082F04AtanMagnitude) = q11EdgeS004G030082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082F04AtanIndex_exact : atIdx q11EdgeS004G030082F04AtanReduced = q11EdgeS004G030082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G030082F04AtanReduced = N3.frac (5851776678550000000000) (40212725544055038626149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (40212725544055038626149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40212725544055038626148 rfl
  have hInt12 : (1 : Int) * 40212725544055038626149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6601487884344961373851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (40212725544055038626149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40212725544055038626148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5851776678550000000000 : Int) * 8 < (3 : Int) * 40212725544055038626149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73823963203765115878446 rfl
  have hBridge25 : q11EdgeS004G030082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G030082F04AtanIndex]
theorem q11EdgeS004G030082F04AtanRatio_exact : (q11EdgeS004G030082F04AtanReduced - (q11EdgeS004G030082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082F04AtanReduced * ((q11EdgeS004G030082F04AtanIndex : Rat) / 4)) = q11EdgeS004G030082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G030082F04AtanReduced = N3.frac (5851776678550000000000) (40212725544055038626149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G030082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G030082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160850902176220154504596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 4 - (1 : Int) * 40212725544055038626149) * (160850902176220154504596 : Int) = (-16805618829855038626149 : Int) * 40212725544055038626149 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082F04AtanReduced - ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-16805618829855038626149) (160850902176220154504596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (40212725544055038626149 : Int) = (1462944169637500000000 : Int) * 40212725544055038626149 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082F04AtanReduced * ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1462944169637500000000) (40212725544055038626149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 40212725544055038626149 + (1462944169637500000000 : Int) * 1) * (40212725544055038626149 : Int) = (41675669713692538626149 : Int) * 1 * 40212725544055038626149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082F04AtanReduced * ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (41675669713692538626149) (40212725544055038626149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (160850902176220154504596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40212725544055038626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166702678854770154504596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41675669713692538626149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-16805618829855038626149 : Int) * 40212725544055038626149 * (166702678854770154504596 : Int) = (-16805618829855038626149 : Int) * 160850902176220154504596 * (41675669713692538626149 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082F04AtanReduced - ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F04AtanReduced * ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16805618829855038626149) (166702678854770154504596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082F04AtanRatio = N3.frac (-16805618829855038626149) (166702678854770154504596) := rfl
  have hInt35 : (166702678854770154504596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (166702678854770154504596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-16805618829855038626149 : Int) * 166702678854770154504596 = (-16805618829855038626149 : Int) * 166702678854770154504596 := rfl
  have hBridge38 : ((q11EdgeS004G030082F04AtanReduced - ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F04AtanReduced * ((q11EdgeS004G030082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082F04AtanDown_exact : rdn q11EdgeS004G030082F04AtanRatio = q11EdgeS004G030082F04AtanDown := by
  have hBridge1 : q11EdgeS004G030082F04AtanRatio = N3.frac (-16805618829855038626149) (166702678854770154504596) := rfl
  have hInt2 : 0 < (166702678854770154504596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-110843889507 : Int) * 166702678854770154504596 ≤ (-16805618829855038626149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102138399836315639359548 rfl
  have hInt4 : (-16805618829855038626149 : Int) * 1099511627776 < ((-110843889507 : Int)+1) * 166702678854770154504596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64564279018454515145047 rfl
  have hBridge5 : (rdn q11EdgeS004G030082F04AtanRatio) = N3.frac (-110843889507) 1099511627776 := root129_rdn_cert (-110843889507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110843889507 : Int) * 1099511627776 = (-110843889507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082F04AtanRatio) = q11EdgeS004G030082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082F04AtanUp_exact : rup q11EdgeS004G030082F04AtanRatio = q11EdgeS004G030082F04AtanUp := by
  have hBridge1 : q11EdgeS004G030082F04AtanRatio = N3.frac (-16805618829855038626149) (166702678854770154504596) := rfl
  have hInt2 : 0 < (166702678854770154504596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-110843889506 : Int)-1) * 166702678854770154504596 < (-16805618829855038626149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102138399836315639359547 rfl
  have hInt4 : (-16805618829855038626149 : Int) * 1099511627776 ≤ (-110843889506 : Int) * 166702678854770154504596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64564279018454515145048 rfl
  have hBridge5 : (rup q11EdgeS004G030082F04AtanRatio) = N3.frac (-110843889506) 1099511627776 := root129_rup_cert (-110843889506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F04AtanUp = N3.frac (-55421944753) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110843889506 : Int) * 549755813888 = (-55421944753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082F04AtanRatio) = q11EdgeS004G030082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082F04AtanH0 : Rat := ((990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G030082F04AtanH1 : Rat := ((817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G030082F04AtanH2 : Rat := ((135067355657934365676148019215832034142658186434570404561395293877507534357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G030082F04AtanH3 : Rat := ((15950496398588749242001471803684286458785286418871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G030082F04AtanH4 : Rat := ((13187606705191560699440495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F04AtanP1 : Rat := ((12286367841040024703049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082F04AtanP2 : Rat := ((150954834725342517729775218471272160629896401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082F04AtanP3 : Rat := ((1854686626818960299978775280131135727466577212374512473241658826649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082F04AtanP4 : Rat := ((22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082F04AtanP5 : Rat := ((279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082F04AtanP6 : Rat := ((3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082F04AtanH6_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 6 0 = q11EdgeS004G030082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082F04AtanH5_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 5 1 = q11EdgeS004G030082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12286367841040024703049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH6)) = q11EdgeS004G030082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F04AtanDown ^ 2) 5 0 q11EdgeS004G030082F04AtanH6 q11EdgeS004G030082F04AtanH5 q11EdgeS004G030082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ebcc6abf2c16a80 : q11EdgeS004G030082F04AtanH4 = N3.frac (13187606705191560699440495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanH4_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 4 2 = q11EdgeS004G030082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH4 = N3.frac (13187606705191560699440495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ebcc6abf2c16a80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12286367841040024703049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12286367841040024703049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH5) = N3.frac (-12286367841040024703049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12286367841040024703049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187606705191560699440495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH5)) = N3.frac (13187606705191560699440495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187606705191560699440495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187606705191560699440495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH5)) = q11EdgeS004G030082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F04AtanDown ^ 2) 4 1 q11EdgeS004G030082F04AtanH5 q11EdgeS004G030082F04AtanH4 q11EdgeS004G030082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_803061fdbfc379ec : q11EdgeS004G030082F04AtanH3 = N3.frac (15950496398588749242001471803684286458785286418871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanH3_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 3 3 = q11EdgeS004G030082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH3 = N3.frac (15950496398588749242001471803684286458785286418871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_803061fdbfc379ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F04AtanH4 = N3.frac (13187606705191560699440495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ebcc6abf2c16a80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12286367841040024703049 : Int) * (13187606705191560699440495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18003087435883265462723050884975251061424507695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH4) = N3.frac (-18003087435883265462723050884975251061424507695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18003087435883265462723050884975251061424507695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15950496398588749242001471803684286458785286418871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH4)) = N3.frac (15950496398588749242001471803684286458785286418871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15950496398588749242001471803684286458785286418871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15950496398588749242001471803684286458785286418871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH4)) = q11EdgeS004G030082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F04AtanDown ^ 2) 3 2 q11EdgeS004G030082F04AtanH4 q11EdgeS004G030082F04AtanH3 q11EdgeS004G030082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19b28a4a93b25f06 : q11EdgeS004G030082F04AtanH2 = N3.frac (135067355657934365676148019215832034142658186434570404561395293877507534357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanH2_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 2 4 = q11EdgeS004G030082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH2 = N3.frac (135067355657934365676148019215832034142658186434570404561395293877507534357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19b28a4a93b25f06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F04AtanH3 = N3.frac (15950496398588749242001471803684286458785286418871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_803061fdbfc379ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12286367841040024703049 : Int) * (15950496398588749242001471803684286458785286418871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-195973666000245540353177668274538315211614724970451042793676724404837679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH3) = N3.frac (-195973666000245540353177668274538315211614724970451042793676724404837679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-195973666000245540353177668274538315211614724970451042793676724404837679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135067355657934365676148019215832034142658186434570404561395293877507534357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH3)) = N3.frac (135067355657934365676148019215832034142658186434570404561395293877507534357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135067355657934365676148019215832034142658186434570404561395293877507534357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135067355657934365676148019215832034142658186434570404561395293877507534357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH3)) = q11EdgeS004G030082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F04AtanDown ^ 2) 2 3 q11EdgeS004G030082F04AtanH3 q11EdgeS004G030082F04AtanH2 q11EdgeS004G030082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f1577d724f08995 : q11EdgeS004G030082F04AtanH1 = N3.frac (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanH1_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 1 5 = q11EdgeS004G030082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH1 = N3.frac (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f1577d724f08995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F04AtanH2 = N3.frac (135067355657934365676148019215832034142658186434570404561395293877507534357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19b28a4a93b25f06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12286367841040024703049 : Int) * (135067355657934365676148019215832034142658186434570404561395293877507534357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1659487214929960217733981737056168744919252771071109792469039409295806405085600740079899090154493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH2) = N3.frac (-1659487214929960217733981737056168744919252771071109792469039409295806405085600740079899090154493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1659487214929960217733981737056168744919252771071109792469039409295806405085600740079899090154493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH2)) = N3.frac (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH2)) = q11EdgeS004G030082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F04AtanDown ^ 2) 1 4 q11EdgeS004G030082F04AtanH2 q11EdgeS004G030082F04AtanH1 q11EdgeS004G030082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_662a5662e02295c0 : q11EdgeS004G030082F04AtanH0 = N3.frac (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanH0_exact : hsum (-q11EdgeS004G030082F04AtanDown ^ 2) 0 6 = q11EdgeS004G030082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge8 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (-12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F04AtanH0 = N3.frac (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_662a5662e02295c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F04AtanH1 = N3.frac (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f1577d724f08995
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12286367841040024703049 : Int) * (817376547184760501068881411664109057887283482794097987052203900783667175210289809538600706200118281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3347529641117058586400012559368686082779859691941657335144382889168258729180294288427373089517678606347747582788567112923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH1) = N3.frac (-3347529641117058586400012559368686082779859691941657335144382889168258729180294288427373089517678606347747582788567112923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3347529641117058586400012559368686082779859691941657335144382889168258729180294288427373089517678606347747582788567112923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH1)) = N3.frac (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F04AtanDown ^ 2)) * q11EdgeS004G030082F04AtanH1)) = q11EdgeS004G030082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F04AtanDown ^ 2) 0 5 q11EdgeS004G030082F04AtanH1 q11EdgeS004G030082F04AtanH0 q11EdgeS004G030082F04AtanH1_exact hBridge33
theorem q11EdgeS004G030082F04AtanP0_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b365d109e366ba7 : q11EdgeS004G030082F04AtanP1 = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanP1_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP1 = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b365d109e366ba7
  have hBridge2 : q11EdgeS004G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge10 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12286367841040024703049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04AtanP0 * (q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12286367841040024703049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12286367841040024703049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F04AtanP0 * (q11EdgeS004G030082F04AtanDown ^ 2)) = q11EdgeS004G030082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04AtanDown ^ 2) 0 q11EdgeS004G030082F04AtanP0 q11EdgeS004G030082F04AtanP1 q11EdgeS004G030082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8955bbadc05617f8 : q11EdgeS004G030082F04AtanP2 = N3.frac (150954834725342517729775218471272160629896401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanP2_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP2 = N3.frac (150954834725342517729775218471272160629896401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8955bbadc05617f8
  have hBridge2 : q11EdgeS004G030082F04AtanP1 = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b365d109e366ba7
  have hBridge3 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge10 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12286367841040024703049 : Int) * (12286367841040024703049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (150954834725342517729775218471272160629896401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04AtanP1 * (q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (150954834725342517729775218471272160629896401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150954834725342517729775218471272160629896401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (150954834725342517729775218471272160629896401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F04AtanP1 * (q11EdgeS004G030082F04AtanDown ^ 2)) = q11EdgeS004G030082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04AtanDown ^ 2) 1 q11EdgeS004G030082F04AtanP1 q11EdgeS004G030082F04AtanP2 q11EdgeS004G030082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d10f11ee1ed805c0 : q11EdgeS004G030082F04AtanP3 = N3.frac (1854686626818960299978775280131135727466577212374512473241658826649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanP3_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP3 = N3.frac (1854686626818960299978775280131135727466577212374512473241658826649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d10f11ee1ed805c0
  have hBridge2 : q11EdgeS004G030082F04AtanP2 = N3.frac (150954834725342517729775218471272160629896401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8955bbadc05617f8
  have hBridge3 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge10 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150954834725342517729775218471272160629896401 : Int) * (12286367841040024703049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1854686626818960299978775280131135727466577212374512473241658826649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04AtanP2 * (q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (1854686626818960299978775280131135727466577212374512473241658826649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1854686626818960299978775280131135727466577212374512473241658826649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1854686626818960299978775280131135727466577212374512473241658826649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F04AtanP2 * (q11EdgeS004G030082F04AtanDown ^ 2)) = q11EdgeS004G030082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04AtanDown ^ 2) 2 q11EdgeS004G030082F04AtanP2 q11EdgeS004G030082F04AtanP3 q11EdgeS004G030082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_001026754401bd63 : q11EdgeS004G030082F04AtanP4 = N3.frac (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanP4_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP4 = N3.frac (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_001026754401bd63
  have hBridge2 : q11EdgeS004G030082F04AtanP3 = N3.frac (1854686626818960299978775280131135727466577212374512473241658826649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d10f11ee1ed805c0
  have hBridge3 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge10 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1854686626818960299978775280131135727466577212374512473241658826649 : Int) * (12286367841040024703049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04AtanP3 * (q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F04AtanP3 * (q11EdgeS004G030082F04AtanDown ^ 2)) = q11EdgeS004G030082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04AtanDown ^ 2) 3 q11EdgeS004G030082F04AtanP3 q11EdgeS004G030082F04AtanP4 q11EdgeS004G030082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ff714f7f7d4bb14 : q11EdgeS004G030082F04AtanP5 = N3.frac (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanP5_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP5 = N3.frac (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ff714f7f7d4bb14
  have hBridge2 : q11EdgeS004G030082F04AtanP4 = N3.frac (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_001026754401bd63
  have hBridge3 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge10 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22787362126955475240202317949858522706341445161732601645287410099151711347761795992752801 : Int) * (12286367841040024703049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04AtanP4 * (q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F04AtanP4 * (q11EdgeS004G030082F04AtanDown ^ 2)) = q11EdgeS004G030082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04AtanDown ^ 2) 4 q11EdgeS004G030082F04AtanP4 q11EdgeS004G030082F04AtanP5 q11EdgeS004G030082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6af599e09d83514 : q11EdgeS004G030082F04AtanP6 = N3.frac (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanP6_exact : (q11EdgeS004G030082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G030082F04AtanP6 = N3.frac (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6af599e09d83514
  have hBridge2 : q11EdgeS004G030082F04AtanP5 = N3.frac (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ff714f7f7d4bb14
  have hBridge3 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110843889507 : Int) * (-110843889507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12286367841040024703049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F04AtanDown ^ 2) = (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanDown) := pow_two q11EdgeS004G030082F04AtanDown
  have hBridge10 : (q11EdgeS004G030082F04AtanDown ^ 2) = N3.frac (12286367841040024703049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279973913218759167632494931527732573601586388443459620867722789803591045102732128507255012724469490016087990249 : Int) * (12286367841040024703049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F04AtanP5 * (q11EdgeS004G030082F04AtanDown ^ 2)) = N3.frac (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F04AtanP5 * (q11EdgeS004G030082F04AtanDown ^ 2)) = q11EdgeS004G030082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F04AtanDown ^ 2) 5 q11EdgeS004G030082F04AtanP5 q11EdgeS004G030082F04AtanP6 q11EdgeS004G030082F04AtanP5_exact hBridge19
def q11EdgeS004G030082F04AtanSeries : QI := ⟨((-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199 : Rat) / (385 * 2 ^ 520)), ((-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS004G030082F04AtanShifted : QI := ⟨((18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497 : Rat) / (36716461181640625 * 2 ^ 520)), ((18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS004G030082F04AtanPositive : QI := ⟨((179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281 : Rat) / (36716461181640625 * 2 ^ 520)), ((179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS004G030082F04AtanValue : QI := ⟨((784111298231 : Rat) / 549755813888), ((98013912279 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e261776b6b6557d3 : q11EdgeS004G030082F04AtanSeries.lo = N3.frac (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c023723f60c8124 : q11EdgeS004G030082F04AtanSeries.hi = N3.frac (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanSeries_exact : atser q11EdgeS004G030082F04AtanRatio = q11EdgeS004G030082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082F04AtanRatio q11EdgeS004G030082F04AtanDown q11EdgeS004G030082F04AtanUp q11EdgeS004G030082F04AtanH0 q11EdgeS004G030082F04AtanP6 q11EdgeS004G030082F04AtanSeries
    q11EdgeS004G030082F04AtanDown_exact q11EdgeS004G030082F04AtanUp_exact q11EdgeS004G030082F04AtanH0_exact q11EdgeS004G030082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F04AtanDown = N3.frac (-110843889507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082F04AtanUp = N3.frac (-55421944753) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082F04AtanH0 = N3.frac (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_662a5662e02295c0
  have hBridge7 : q11EdgeS004G030082F04AtanP6 = N3.frac (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6af599e09d83514
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-110843889507 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110843889506 rfl
  have hBridge11 : q11EdgeS004G030082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-110843889507 : Int) * (990818673422342748431128868661790885534156870547309395104659469378981075747303565643986087923335386496474973626719217836837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-109826195558298477152182745917225463868887768833350865207123880924705028268378113883429115228819374667718411821670804044819823982369359 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanH0) = N3.frac (-109826195558298477152182745917225463868887768833350865207123880924705028268378113883429115228819374667718411821670804044819823982369359) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082F04AtanDown) = N3.frac (110843889507) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-110843889507) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (110843889507 : Int) * (3439862483701093307861861164778567513944091633721744364244011636197096451236527141543089742666062325445747663815589574451371432569201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (381287737062638575031737273368089857637358574823736147493563187389053240715083427999608788915462076000483928570978592814548965216316816775273907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) = N3.frac (381287737062638575031737273368089857637358574823736147493563187389053240715083427999608788915462076000483928570978592814548965216316816775273907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (381287737062638575031737273368089857637358574823736147493563187389053240715083427999608788915462076000483928570978592814548965216316816775273907 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29329825927895275002441328720622296741335274986441242114889475953004095439621802153816060685804775076960302197767584062657612708947447444251839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) / (13 : Rat)) = N3.frac (29329825927895275002441328720622296741335274986441242114889475953004095439621802153816060685804775076960302197767584062657612708947447444251839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-109826195558298477152182745917225463868887768833350865207123880924705028268378113883429115228819374667718411821670804044819823982369359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (29329825927895275002441328720622296741335274986441242114889475953004095439621802153816060685804775076960302197767584062657612708947447444251839 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanH0) - (((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) / (13 : Rat))) = N3.frac (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-109826195558298477152182745917225463868887768833350865207123880924705028268378113883429115228819374667718411821670804044819823982369359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (29329825927895275002441328720622296741335274986441242114889475953004095439621802153816060685804775076960302197767584062657612708947447444251839 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-132771723480461240691789159396855699025368576982039897983832137481243541621456978005579947760916768070259811157531071659822256672021264818950829938387093503169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanH0) + (((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) / (13 : Rat))) = N3.frac (-132771723480461240691789159396855699025368576982039897983832137481243541621456978005579947760916768070259811157531071659822256672021264818950829938387093503169) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55421944753 : Int) * 1099511627776 - (-110843889507 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G030082F04AtanUp - q11EdgeS004G030082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-132771723480461240691789159396855699025368576982039897983832137481243541621456978005579947760916768070259811157531071659822256672021264818950829938387093503169 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanH0) + (((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F04AtanUp - q11EdgeS004G030082F04AtanDown)) = N3.frac (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082F04AtanSeries.lo = N3.frac (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e261776b6b6557d3
  have hBridge53 : q11EdgeS004G030082F04AtanSeries.hi = N3.frac (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c023723f60c8124
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanH0) - (((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) / (13 : Rat))) = q11EdgeS004G030082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082F04AtanDown * q11EdgeS004G030082F04AtanH0) + (((-q11EdgeS004G030082F04AtanDown) * q11EdgeS004G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F04AtanUp - q11EdgeS004G030082F04AtanDown)) = q11EdgeS004G030082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_622b2272828505c8 : q11EdgeS004G030082F04AtanShifted.lo = N3.frac (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1375360dec58737d : q11EdgeS004G030082F04AtanShifted.hi = N3.frac (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanShifted_exact : atanS q11EdgeS004G030082F04AtanReduced = q11EdgeS004G030082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082F04AtanReduced q11EdgeS004G030082F04AtanRatio q11EdgeS004G030082F04AtanIndex q11EdgeS004G030082F04AtanSeries q11EdgeS004G030082F04AtanShifted
    q11EdgeS004G030082F04AtanIndex_exact q11EdgeS004G030082F04AtanRatio_exact q11EdgeS004G030082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082F04AtanSeries.lo = N3.frac (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e261776b6b6557d3
  have hBridge9 : q11EdgeS004G030082F04AtanSeries.hi = N3.frac (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c023723f60c8124
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-132771723480483824657753638758607578848483456150530726145571697237672006517940791159068456548575206436987880834340331092514537711749511180736719472919167419199 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G030082F04AtanSeries.lo) = N3.frac (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-132771723479259367499917502387773784091898207954326687698906123588162766192001209886134337997170450220580366748634538291340515122206517348314303948544171785409 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G030082F04AtanSeries.hi) = N3.frac (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082F04AtanShifted.lo = N3.frac (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_622b2272828505c8
  have hBridge21 : q11EdgeS004G030082F04AtanShifted.hi = N3.frac (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1375360dec58737d
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G030082F04AtanSeries.lo) = q11EdgeS004G030082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G030082F04AtanSeries.hi) = q11EdgeS004G030082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0b9daacb0f64f90d : q11EdgeS004G030082F04AtanPositive.lo = N3.frac (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9418ff6a94f67290 : q11EdgeS004G030082F04AtanPositive.hi = N3.frac (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F04AtanPositive_exact : atanP q11EdgeS004G030082F04AtanMagnitude = q11EdgeS004G030082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082F04AtanMagnitude q11EdgeS004G030082F04AtanReduced q11EdgeS004G030082F04AtanShifted q11EdgeS004G030082F04AtanPositive
    q11EdgeS004G030082F04AtanReduced_exact q11EdgeS004G030082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F04AtanMagnitude = N3.frac (40212725544055038626149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (40212725544055038626149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34360948865505038626148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082F04AtanShifted.lo = N3.frac (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_622b2272828505c8
  have hBridge24 : q11EdgeS004G030082F04AtanShifted.hi = N3.frac (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1375360dec58737d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (18211469655339322328598855819153224491329155084890290571394684470362947003758963037441560815588722260579236314554811997113167096758296899581680861143191349638722198688893199 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F04AtanShifted.hi) = N3.frac (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (18211469655222548994049993030954364370855934259327777712497064627827507235105431991077677541795229581319487898859578384591014990527683766841020433119387014840115230677792497 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F04AtanShifted.lo) = N3.frac (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082F04AtanPositive.lo = N3.frac (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b9daacb0f64f90d
  have hBridge46 : q11EdgeS004G030082F04AtanPositive.hi = N3.frac (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9418ff6a94f67290
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F04AtanShifted.hi) = q11EdgeS004G030082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F04AtanShifted.lo) = q11EdgeS004G030082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082F04AtanValue_exact : atanI q11EdgeS004G030082F04AtanArgument = q11EdgeS004G030082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082F04AtanArgument q11EdgeS004G030082F04AtanMagnitude q11EdgeS004G030082F04AtanPositive q11EdgeS004G030082F04AtanValue
    q11EdgeS004G030082F04AtanMagnitude_exact q11EdgeS004G030082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F04AtanArgument = N3.frac (40212725544055038626149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (40212725544055038626149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40212725544055038626149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F04AtanPositive.lo = N3.frac (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b9daacb0f64f90d
  have hBridge10 : q11EdgeS004G030082F04AtanPositive.hi = N3.frac (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9418ff6a94f67290
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1568222596462 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108530986492603086489758945555638100358657309581396366748673998874486534040416426514119287793197919507916592648460572859097923117317604776542947197311620294640659804828205056 rfl
  have hInt13 : (179748983152015352286554722196790352063623262128203098812261574731967114143118828865196096857059887581187232283717436673059732180675310753470488130127021848168841217825175281 : Int) * 1099511627776 < ((1568222596462 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17494551911398375505748857772224467001683409191261627646432718797214617121163543848886610761349390542392544690450489874756941259698982856010201114879355705359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS004G030082F04AtanPositive.lo) = N3.frac (1568222596462) 1099511627776 := root129_rdn_cert (1568222596462 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1568222596464 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110899087932085891716105999429840956513698861406125126570240625700550521618765267959665539517008330374910063339457649543093593811481397394257912067769184167635189131995250687 rfl
  have hInt17 : (179748983152132125621733712677009219494074021970404924507960898168365843883747893499918485886661280112262010192185406835833429973600479199880422880035909121130213927397230863 : Int) * 1099511627776 ≤ (1568222596464 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15126450471915570279401803898021610846641857366532867824866091971150629542814702403340359037538979675399073999453413190761270565535190238295236244421791832364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS004G030082F04AtanPositive.hi) = N3.frac (1568222596464) 1099511627776 := root129_rup_cert (1568222596464 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082F04AtanValue.lo = N3.frac (784111298231) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G030082F04AtanValue.hi = N3.frac (98013912279) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568222596462 : Int) * 549755813888 = (784111298231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082F04AtanPositive.lo) = q11EdgeS004G030082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568222596464 : Int) * 68719476736 = (98013912279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082F04AtanPositive.hi) = q11EdgeS004G030082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082F04 : EV := ⟨⟨((3753671960245 : Rat) / 549755813888), ((1876835980135 : Rat) / 274877906944)⟩, ⟨((2048570075331 : Rat) / 1099511627776), ((4097140150677 : Rat) / 2199023255552)⟩, ⟨((784111298231 : Rat) / 549755813888), ((98013912279 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G030082F04AtU_exact : edge q11EdgeS004G030082F04U q11EdgeS004G030082Y = q11EdgeS004G030082F04 := by
  refine q11Edge082_exact q11EdgeS004G030082F04U q11EdgeS004G030082Y q11EdgeS004G030082F04LogArgument q11EdgeS004G030082F04AtanArgument q11EdgeS004G030082F04LogValue q11EdgeS004G030082F04AtanValue q11EdgeS004G030082F04
    q11EdgeS004G030082F04LogArgument_exact q11EdgeS004G030082F04AtanArgument_exact q11EdgeS004G030082F04LogValue_exact q11EdgeS004G030082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F04U = N3.frac (40212725544055038626149) (6305973962953478005000) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (40212725544055038626149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40212725544055038626149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082F04LogValue.lo = N3.frac (2048570075331) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G030082F04LogValue.hi = N3.frac (4097140150677) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2048570075331 : Int) * (1099511627776 : Int) = (2048570075331 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) = N3.frac (2048570075331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4097140150677 : Int) * (2199023255552 : Int) = (4097140150677 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) = N3.frac (4097140150677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082F04AtanValue.lo = N3.frac (784111298231) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G030082F04AtanValue.hi = N3.frac (98013912279) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2048570075331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (949058447555 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) - (1 : Rat)) = N3.frac (949058447555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386698339344010424367632613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40212725544055038626149 : Int) * (949058447555 : Int) * (1386698339344010424367632613376000 : Int) = (7632845375359233543601705993623139 : Int) * 6305973962953478005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) - (1 : Rat))) = N3.frac (7632845375359233543601705993623139) (1386698339344010424367632613376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (784111298231 : Int) * (5416790388062540720186064896 : Int) = (7169444075587077610382890625 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.lo) = N3.frac (7169444075587077610382890625) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386698339344010424367632613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386698339344010424367632613376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7632845375359233543601705993623139 : Int) * 5416790388062540720186064896 + (7169444075587077610382890625 : Int) * 1386698339344010424367632613376000) * (1386698339344010424367632613376000 : Int) = (9468223058709525411859725993623139 : Int) * 1386698339344010424367632613376000 * 5416790388062540720186064896 := rfl
  have hBridge57 : ((q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.lo)) = N3.frac (9468223058709525411859725993623139) (1386698339344010424367632613376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4097140150677 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1898116895125 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) - (1 : Rat)) = N3.frac (1898116895125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110935867147520833949410609070080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (40212725544055038626149 : Int) * (1898116895125 : Int) * (110935867147520833949410609070080 : Int) = (610627630033564210553423084124989 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) - (1 : Rat))) = N3.frac (610627630033564210553423084124989) (110935867147520833949410609070080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (677098798507817590023258112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (98013912279 : Int) * (677098798507817590023258112 : Int) = (896180509449527626430390625 : Int) * 1261194792590695601 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.hi) = N3.frac (896180509449527626430390625) (677098798507817590023258112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110935867147520833949410609070080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (677098798507817590023258112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110935867147520833949410609070080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((610627630033564210553423084124989 : Int) * 677098798507817590023258112 + (896180509449527626430390625 : Int) * 110935867147520833949410609070080) * (110935867147520833949410609070080 : Int) = (757457844701774816867778284124989 : Int) * 110935867147520833949410609070080 * 677098798507817590023258112 := rfl
  have hBridge77 : ((q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.hi)) = N3.frac (757457844701774816867778284124989) (110935867147520833949410609070080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386698339344010424367632613376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7507343920490 : Int) * 1386698339344010424367632613376000 ≤ (9468223058709525411859725993623139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132265478792489863752303314468864 rfl
  have hInt80 : (9468223058709525411859725993623139 : Int) * 1099511627776 < ((7507343920490 : Int)+1) * 1386698339344010424367632613376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254432860551520560615329298907135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.lo))) = N3.frac (7507343920490) 1099511627776 := root129_rdn_cert (7507343920490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110935867147520833949410609070080 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7507343920540 : Int)-1) * 110935867147520833949410609070080 < (757457844701774816867778284124989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86337954544149858436615025721343 rfl
  have hInt84 : (757457844701774816867778284124989 : Int) * 1099511627776 ≤ (7507343920540 : Int) * 110935867147520833949410609070080 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24597912603370975512795583348736 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.hi))) = N3.frac (7507343920540) 1099511627776 := root129_rup_cert (7507343920540 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082F04.g.lo = N3.frac (3753671960245) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7507343920490 : Int) * 549755813888 = (3753671960245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.lo))) = q11EdgeS004G030082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082F04.g.hi = N3.frac (1876835980135) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7507343920540 : Int) * 274877906944 = (1876835980135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F04AtanValue.hi))) = q11EdgeS004G030082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082F04.l.lo = N3.frac (2048570075331) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2048570075331 : Int) * 1099511627776 = (2048570075331 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.lo) = q11EdgeS004G030082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082F04.l.hi = N3.frac (4097140150677) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4097140150677 : Int) * 2199023255552 = (4097140150677 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F04LogValue.hi) = q11EdgeS004G030082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082F04.a.lo = N3.frac (784111298231) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (784111298231 : Int) * 549755813888 = (784111298231 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G030082F04AtanValue.lo = q11EdgeS004G030082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082F04.a.hi = N3.frac (98013912279) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (98013912279 : Int) * 68719476736 = (98013912279 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G030082F04AtanValue.hi = q11EdgeS004G030082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082F04_exact : edge (q11EdgeS004G030082X + frequencyEdge 4) q11EdgeS004G030082Y = q11EdgeS004G030082F04 := by
  rw [q11EdgeS004G030082F04U_exact]
  exact q11EdgeS004G030082F04AtU_exact

end Li2Lean.P0.Q11Data
end
