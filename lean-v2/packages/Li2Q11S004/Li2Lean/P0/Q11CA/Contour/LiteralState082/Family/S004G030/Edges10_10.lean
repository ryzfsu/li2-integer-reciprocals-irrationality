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
def q11EdgeS004G030082F01U : Rat := ((21294803655194604611149 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082F01LogArgument : Rat := ((487711953008911163024691528853870453495100201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082F01AtanArgument : Rat := ((21294803655194604611149 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082F01U_exact : q11EdgeS004G030082X + frequencyEdge 1 = q11EdgeS004G030082F01U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 2 + (3 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (21294803655194604611149 : Int) * 6305973962953478005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G030082X + frequencyEdge 1) = N3.frac (21294803655194604611149) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082F01U = N3.frac (21294803655194604611149) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21294803655194604611149 : Int) * 6305973962953478005000 = (21294803655194604611149 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X + frequencyEdge 1) = q11EdgeS004G030082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082F01LogArgument_exact : q11EdgeS004G030082F01U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082F01LogArgument := by
  have hBridge1 : q11EdgeS004G030082F01U = N3.frac (21294803655194604611149) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21294803655194604611149 : Int) * (21294803655194604611149 : Int) * (39765307621447192390648531926018780025000000 : Int) = (453468662713289492994589028853870453495100201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082F01U * q11EdgeS004G030082F01U) = N3.frac (453468662713289492994589028853870453495100201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01U ^ 2) = (q11EdgeS004G030082F01U * q11EdgeS004G030082F01U) := pow_two q11EdgeS004G030082F01U
  have hBridge8 : (q11EdgeS004G030082F01U ^ 2) = N3.frac (453468662713289492994589028853870453495100201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453468662713289492994589028853870453495100201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (487711953008911163024691528853870453495100201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082F01U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (487711953008911163024691528853870453495100201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082F01LogArgument = N3.frac (487711953008911163024691528853870453495100201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (487711953008911163024691528853870453495100201 : Int) * 39765307621447192390648531926018780025000000 = (487711953008911163024691528853870453495100201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082F01U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082F01AtanArgument_exact : q11EdgeS004G030082F01U / q11EdgeS004G030082Y = q11EdgeS004G030082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G030082F01U = N3.frac (21294803655194604611149) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21294803655194604611149 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (21294803655194604611149 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082F01U / q11EdgeS004G030082Y) = N3.frac (21294803655194604611149) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082F01AtanArgument = N3.frac (21294803655194604611149) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21294803655194604611149 : Int) * 5851776678550000000000 = (21294803655194604611149 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082F01U / q11EdgeS004G030082Y) = q11EdgeS004G030082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082F01LogK : Int := 4
def q11EdgeS004G030082F01LogDown : Rat := ((842827887255 : Rat) / 1099511627776)
def q11EdgeS004G030082F01LogUp : Rat := ((105353485907 : Rat) / 137438953472)
def q11EdgeS004G030082F01LogY : Rat := ((-256683740521 : Rat) / 1942339515031)
theorem q11EdgeS004G030082F01LogK_exact : logRed q11EdgeS004G030082F01LogArgument = q11EdgeS004G030082F01LogK := by
  have hBridge1 : q11EdgeS004G030082F01LogArgument = N3.frac (487711953008911163024691528853870453495100201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17116233707838843203718739204645315836939801 : Int) * 487711953008911163024691528853870453495100201 + (-209926497973442186755628459472506103190887668 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082F01LogArgument.num = (487711953008911163024691528853870453495100201 : Int) ∧ q11EdgeS004G030082F01LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (17116233707838843203718739204645315836939801) (-209926497973442186755628459472506103190887668) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 487711953008911163024691528853870453495100201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (487711953008911163024691528853870453495100201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 487711953008911163024691528853870453495100201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (636244921943155078250376510816300480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (487711953008911163024691528853870453495100201 : Int) * 1 * (636244921943155078250376510816300480400000000 : Int) = (487711953008911163024691528853870453495100201 : Int) * 39765307621447192390648531926018780025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082F01LogArgument / pow2z (4 : Int)) = N3.frac (487711953008911163024691528853870453495100201) (636244921943155078250376510816300480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (636244921943155078250376510816300480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636244921943155078250376510816300480399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (487711953008911163024691528853870453495100201 : Int) * 3 ≤ (4 : Int) * 636244921943155078250376510816300480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1081843828745886823927431456703590561114699397 rfl
  have hBridge42 : (q11EdgeS004G030082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (636244921943155078250376510816300480400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636244921943155078250376510816300480399999999 rfl
  have hInt45 : (2 : Int) * 636244921943155078250376510816300480400000000 ≤ (487711953008911163024691528853870453495100201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190646015140423332573321564929010399685300603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G030082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 487711953008911163024691528853870453495100201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G030082F01LogDown_exact : rdn (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK) = q11EdgeS004G030082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogArgument = N3.frac (487711953008911163024691528853870453495100201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (636244921943155078250376510816300480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487711953008911163024691528853870453495100201 : Int) * 1 * (636244921943155078250376510816300480400000000 : Int) = (487711953008911163024691528853870453495100201 : Int) * 39765307621447192390648531926018780025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK) = N3.frac (487711953008911163024691528853870453495100201) (636244921943155078250376510816300480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (636244921943155078250376510816300480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (842827887255 : Int) * 636244921943155078250376510816300480400000000 ≤ (487711953008911163024691528853870453495100201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568150080066850050815984649455393139734782976 rfl
  have hInt18 : (487711953008911163024691528853870453495100201 : Int) * 1099511627776 < ((842827887255 : Int)+1) * 636244921943155078250376510816300480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68094841876305027434391861360907340665217023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK)) = N3.frac (842827887255) 1099511627776 := root129_rdn_cert (842827887255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F01LogDown = N3.frac (842827887255) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842827887255 : Int) * 1099511627776 = (842827887255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK)) = q11EdgeS004G030082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F01LogUp_exact : rup (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK) = q11EdgeS004G030082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogArgument = N3.frac (487711953008911163024691528853870453495100201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (636244921943155078250376510816300480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487711953008911163024691528853870453495100201 : Int) * 1 * (636244921943155078250376510816300480400000000 : Int) = (487711953008911163024691528853870453495100201 : Int) * 39765307621447192390648531926018780025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK) = N3.frac (487711953008911163024691528853870453495100201) (636244921943155078250376510816300480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (636244921943155078250376510816300480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((842827887256 : Int)-1) * 636244921943155078250376510816300480400000000 < (487711953008911163024691528853870453495100201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568150080066850050815984649455393139734782975 rfl
  have hInt18 : (487711953008911163024691528853870453495100201 : Int) * 1099511627776 ≤ (842827887256 : Int) * 636244921943155078250376510816300480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68094841876305027434391861360907340665217024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK)) = N3.frac (842827887256) 1099511627776 := root129_rup_cert (842827887256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082F01LogUp = N3.frac (105353485907) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (842827887256 : Int) * 137438953472 = (105353485907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082F01LogArgument / pow2z q11EdgeS004G030082F01LogK)) = q11EdgeS004G030082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082F01LogY_exact : logCoordinate q11EdgeS004G030082F01LogDown = q11EdgeS004G030082F01LogY := by
  have hBridge1 : q11EdgeS004G030082F01LogDown = N3.frac (842827887255) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((842827887255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256683740521 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082F01LogDown - (1 : Rat)) = N3.frac (-256683740521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((842827887255 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1942339515031 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082F01LogDown + (1 : Rat)) = N3.frac (1942339515031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-256683740521 : Int) * 1099511627776 * (1942339515031 : Int) = (-256683740521 : Int) * 1099511627776 * (1942339515031 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082F01LogDown - (1 : Rat)) / (q11EdgeS004G030082F01LogDown + (1 : Rat))) = N3.frac (-256683740521) (1942339515031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082F01LogDown = ((q11EdgeS004G030082F01LogDown - (1 : Rat)) / (q11EdgeS004G030082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082F01LogDown = N3.frac (-256683740521) (1942339515031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt23 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-256683740521 : Int) * 1942339515031 = (-256683740521 : Int) * 1942339515031 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082F01LogDown = q11EdgeS004G030082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082F01LogH0 : Rat := ((2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988 : Rat) / 2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465)
def q11EdgeS004G030082F01LogH1 : Rat := ((236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203 : Rat) / 701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065)
def q11EdgeS004G030082F01LogH2 : Rat := ((37682686441323702027393208101485832695169486695620314982663044908022105778528 : Rat) / 186060469413838867579976731623446289719689340995265943369779159186509269604665)
def q11EdgeS004G030082F01LogH3 : Rat := ((1428493709470032797985056941937741376579787505476559 : Rat) / 9863562864368040180215073509575783140987648253780053)
def q11EdgeS004G030082F01LogH4 : Rat := ((42092489591990131540403540 : Rat) / 373495596373435167218165139)
def q11EdgeS004G030082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F01LogP1 : Rat := ((65886542647852057351441 : Rat) / 3772682791650860274930961)
def q11EdgeS004G030082F01LogP2 : Rat := ((4341036502087227992656540628538798651784776481 : Rat) / 14233135446418528398578749653067508139953316383521)
def q11EdgeS004G030082F01LogP3 : Rat := ((286015886630652663716654513497486189670501956477916803482965048259121 : Rat) / 53697105169939067122648407394933994147096490907724658981177246518473093681)
def q11EdgeS004G030082F01LogP4 : Rat := ((18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361 : Rat) / 202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441)
def q11EdgeS004G030082F01LogP5 : Rat := ((1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201 : Rat) / 764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801)
def q11EdgeS004G030082F01LogP6 : Rat := ((81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641 : Rat) / 2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761)
theorem q11EdgeS004G030082F01LogH6_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 6 0 = q11EdgeS004G030082F01LogH6 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082F01LogH5_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 5 1 = q11EdgeS004G030082F01LogH5 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65886542647852057351441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3772682791650860274930961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH6)) = q11EdgeS004G030082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 5 0 q11EdgeS004G030082F01LogH6 q11EdgeS004G030082F01LogH5 q11EdgeS004G030082F01LogH6_exact hBridge32
theorem q11EdgeS004G030082F01LogH4_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 4 2 = q11EdgeS004G030082F01LogH4 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH4 = N3.frac (42092489591990131540403540) (373495596373435167218165139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41499510708159463024240571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65886542647852057351441 : Int) * (1 : Int) * (41499510708159463024240571 : Int) = (65886542647852057351441 : Int) * 3772682791650860274930961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH5) = N3.frac (65886542647852057351441) (41499510708159463024240571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41499510708159463024240571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373495596373435167218165139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41499510708159463024240571 + (65886542647852057351441 : Int) * 9) * (373495596373435167218165139 : Int) = (42092489591990131540403540 : Int) * 9 * 41499510708159463024240571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH5)) = N3.frac (42092489591990131540403540) (373495596373435167218165139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373495596373435167218165139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373495596373435167218165139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42092489591990131540403540 : Int) * 373495596373435167218165139 = (42092489591990131540403540 : Int) * 373495596373435167218165139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH5)) = q11EdgeS004G030082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 4 1 q11EdgeS004G030082F01LogH5 q11EdgeS004G030082F01LogH4 q11EdgeS004G030082F01LogH5_exact hBridge32
theorem q11EdgeS004G030082F01LogH3_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 3 3 = q11EdgeS004G030082F01LogH3 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH3 = N3.frac (1428493709470032797985056941937741376579787505476559) (9863562864368040180215073509575783140987648253780053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F01LogH4 = N3.frac (42092489591990131540403540) (373495596373435167218165139) := rfl
  have hInt19 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373495596373435167218165139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1409080409195434311459296215653683305855378321968579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65886542647852057351441 : Int) * (42092489591990131540403540 : Int) * (1409080409195434311459296215653683305855378321968579 : Int) = (2773328610656926646537246612008295817772740501140 : Int) * 3772682791650860274930961 * 373495596373435167218165139 := rfl
  have hBridge23 : ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH4) = N3.frac (2773328610656926646537246612008295817772740501140) (1409080409195434311459296215653683305855378321968579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1409080409195434311459296215653683305855378321968579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9863562864368040180215073509575783140987648253780053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1409080409195434311459296215653683305855378321968579 + (2773328610656926646537246612008295817772740501140 : Int) * 7) * (9863562864368040180215073509575783140987648253780053 : Int) = (1428493709470032797985056941937741376579787505476559 : Int) * 7 * 1409080409195434311459296215653683305855378321968579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH4)) = N3.frac (1428493709470032797985056941937741376579787505476559) (9863562864368040180215073509575783140987648253780053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9863562864368040180215073509575783140987648253780053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9863562864368040180215073509575783140987648253780053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1428493709470032797985056941937741376579787505476559 : Int) * 9863562864368040180215073509575783140987648253780053 = (1428493709470032797985056941937741376579787505476559 : Int) * 9863562864368040180215073509575783140987648253780053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH4)) = q11EdgeS004G030082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 3 2 q11EdgeS004G030082F01LogH4 q11EdgeS004G030082F01LogH3 q11EdgeS004G030082F01LogH4_exact hBridge32
theorem q11EdgeS004G030082F01LogH2_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 2 4 = q11EdgeS004G030082F01LogH2 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH2 = N3.frac (37682686441323702027393208101485832695169486695620314982663044908022105778528) (186060469413838867579976731623446289719689340995265943369779159186509269604665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F01LogH3 = N3.frac (1428493709470032797985056941937741376579787505476559) (9863562864368040180215073509575783140987648253780053) := rfl
  have hInt19 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9863562864368040180215073509575783140987648253780053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37212093882767773515995346324689257943937868199053188673955831837301853920933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65886542647852057351441 : Int) * (1428493709470032797985056941937741376579787505476559 : Int) * (37212093882767773515995346324689257943937868199053188673955831837301853920933 : Int) = (94118511711185702279572355359314950246323699313425261741442614144050371519 : Int) * 3772682791650860274930961 * 9863562864368040180215073509575783140987648253780053 := rfl
  have hBridge23 : ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH3) = N3.frac (94118511711185702279572355359314950246323699313425261741442614144050371519) (37212093882767773515995346324689257943937868199053188673955831837301853920933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37212093882767773515995346324689257943937868199053188673955831837301853920933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186060469413838867579976731623446289719689340995265943369779159186509269604665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37212093882767773515995346324689257943937868199053188673955831837301853920933 + (94118511711185702279572355359314950246323699313425261741442614144050371519 : Int) * 5) * (186060469413838867579976731623446289719689340995265943369779159186509269604665 : Int) = (37682686441323702027393208101485832695169486695620314982663044908022105778528 : Int) * 5 * 37212093882767773515995346324689257943937868199053188673955831837301853920933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH3)) = N3.frac (37682686441323702027393208101485832695169486695620314982663044908022105778528) (186060469413838867579976731623446289719689340995265943369779159186509269604665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186060469413838867579976731623446289719689340995265943369779159186509269604665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186060469413838867579976731623446289719689340995265943369779159186509269604665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37682686441323702027393208101485832695169486695620314982663044908022105778528 : Int) * 186060469413838867579976731623446289719689340995265943369779159186509269604665 = (37682686441323702027393208101485832695169486695620314982663044908022105778528 : Int) * 186060469413838867579976731623446289719689340995265943369779159186509269604665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH3)) = q11EdgeS004G030082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 2 3 q11EdgeS004G030082F01LogH3 q11EdgeS004G030082F01LogH2 q11EdgeS004G030082F01LogH3_exact hBridge32
theorem q11EdgeS004G030082F01LogH1_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 1 5 = q11EdgeS004G030082F01LogH1 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH1 = N3.frac (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203) (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F01LogH2 = N3.frac (37682686441323702027393208101485832695169486695620314982663044908022105778528) (186060469413838867579976731623446289719689340995265943369779159186509269604665) := rfl
  have hInt19 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186060469413838867579976731623446289719689340995265943369779159186509269604665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65886542647852057351441 : Int) * (37682686441323702027393208101485832695169486695620314982663044908022105778528 : Int) * (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) = (2482781927301910566764138923020289958861015498607117546773271506481956708673007965787148109007658848 : Int) * 3772682791650860274930961 * 186060469413838867579976731623446289719689340995265943369779159186509269604665 := rfl
  have hBridge23 : ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH2) = N3.frac (2482781927301910566764138923020289958861015498607117546773271506481956708673007965787148109007658848) (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 + (2482781927301910566764138923020289958861015498607117546773271506481956708673007965787148109007658848 : Int) * 3) * (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) = (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203 : Int) * 3 * 701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH2)) = N3.frac (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203) (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203 : Int) * 701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 = (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203 : Int) * 701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH2)) = q11EdgeS004G030082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 1 4 q11EdgeS004G030082F01LogH2 q11EdgeS004G030082F01LogH1 q11EdgeS004G030082F01LogH2_exact hBridge32
theorem q11EdgeS004G030082F01LogH0_exact : hsum (q11EdgeS004G030082F01LogY ^ 2) 0 6 = q11EdgeS004G030082F01LogH0 := by
  have hBridge1 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt2 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge6 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge8 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082F01LogH0 = N3.frac (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988) (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082F01LogH1 = N3.frac (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203) (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065) := rfl
  have hInt19 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65886542647852057351441 : Int) * (236465158981992284314224424585397465891346224044975852886218710346551891899537352950413478015220503203 : Int) * (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) = (15579871781998151622564368036761100942110216868093371977214745412690462944904743392995696434941599914476737461785747437165523 : Int) * 3772682791650860274930961 * 701947131164071121242380856987131527797455625639106206018336316520209805572593034953878989718638533065 := rfl
  have hBridge23 : ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH1) = N3.frac (15579871781998151622564368036761100942110216868093371977214745412690462944904743392995696434941599914476737461785747437165523) (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 + (15579871781998151622564368036761100942110216868093371977214745412690462944904743392995696434941599914476737461785747437165523 : Int) * 1) * (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) = (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988 : Int) * 1 * 2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH1)) = N3.frac (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988) (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988 : Int) * 2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 = (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988 : Int) * 2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082F01LogY ^ 2) * q11EdgeS004G030082F01LogH1)) = q11EdgeS004G030082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 0 5 q11EdgeS004G030082F01LogH1 q11EdgeS004G030082F01LogH0 q11EdgeS004G030082F01LogH1_exact hBridge32
theorem q11EdgeS004G030082F01LogP0_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F01LogP0 := by
  have hBridge1 : q11EdgeS004G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082F01LogP1_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F01LogP1 := by
  have hBridge1 : q11EdgeS004G030082F01LogP1 = N3.frac (65886542647852057351441) (3772682791650860274930961) := rfl
  have hBridge2 : q11EdgeS004G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt4 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge8 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge10 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (65886542647852057351441 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1 * 3772682791650860274930961 := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogP0 * (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65886542647852057351441 : Int) * 3772682791650860274930961 = (65886542647852057351441 : Int) * 3772682791650860274930961 := rfl
  have hBridge19 : (q11EdgeS004G030082F01LogP0 * (q11EdgeS004G030082F01LogY ^ 2)) = q11EdgeS004G030082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 0 q11EdgeS004G030082F01LogP0 q11EdgeS004G030082F01LogP1 q11EdgeS004G030082F01LogP0_exact hBridge19
theorem q11EdgeS004G030082F01LogP2_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F01LogP2 := by
  have hBridge1 : q11EdgeS004G030082F01LogP2 = N3.frac (4341036502087227992656540628538798651784776481) (14233135446418528398578749653067508139953316383521) := rfl
  have hBridge2 : q11EdgeS004G030082F01LogP1 = N3.frac (65886542647852057351441) (3772682791650860274930961) := rfl
  have hBridge3 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt4 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge8 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge10 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge9.trans hBridge8
  have hInt11 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14233135446418528398578749653067508139953316383521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65886542647852057351441 : Int) * (65886542647852057351441 : Int) * (14233135446418528398578749653067508139953316383521 : Int) = (4341036502087227992656540628538798651784776481 : Int) * 3772682791650860274930961 * 3772682791650860274930961 := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogP1 * (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (4341036502087227992656540628538798651784776481) (14233135446418528398578749653067508139953316383521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14233135446418528398578749653067508139953316383521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14233135446418528398578749653067508139953316383521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4341036502087227992656540628538798651784776481 : Int) * 14233135446418528398578749653067508139953316383521 = (4341036502087227992656540628538798651784776481 : Int) * 14233135446418528398578749653067508139953316383521 := rfl
  have hBridge19 : (q11EdgeS004G030082F01LogP1 * (q11EdgeS004G030082F01LogY ^ 2)) = q11EdgeS004G030082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 1 q11EdgeS004G030082F01LogP1 q11EdgeS004G030082F01LogP2 q11EdgeS004G030082F01LogP1_exact hBridge19
theorem q11EdgeS004G030082F01LogP3_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F01LogP3 := by
  have hBridge1 : q11EdgeS004G030082F01LogP3 = N3.frac (286015886630652663716654513497486189670501956477916803482965048259121) (53697105169939067122648407394933994147096490907724658981177246518473093681) := rfl
  have hBridge2 : q11EdgeS004G030082F01LogP2 = N3.frac (4341036502087227992656540628538798651784776481) (14233135446418528398578749653067508139953316383521) := rfl
  have hBridge3 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt4 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge8 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge10 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge9.trans hBridge8
  have hInt11 : (14233135446418528398578749653067508139953316383521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53697105169939067122648407394933994147096490907724658981177246518473093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4341036502087227992656540628538798651784776481 : Int) * (65886542647852057351441 : Int) * (53697105169939067122648407394933994147096490907724658981177246518473093681 : Int) = (286015886630652663716654513497486189670501956477916803482965048259121 : Int) * 14233135446418528398578749653067508139953316383521 * 3772682791650860274930961 := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogP2 * (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (286015886630652663716654513497486189670501956477916803482965048259121) (53697105169939067122648407394933994147096490907724658981177246518473093681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53697105169939067122648407394933994147096490907724658981177246518473093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53697105169939067122648407394933994147096490907724658981177246518473093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286015886630652663716654513497486189670501956477916803482965048259121 : Int) * 53697105169939067122648407394933994147096490907724658981177246518473093681 = (286015886630652663716654513497486189670501956477916803482965048259121 : Int) * 53697105169939067122648407394933994147096490907724658981177246518473093681 := rfl
  have hBridge19 : (q11EdgeS004G030082F01LogP2 * (q11EdgeS004G030082F01LogY ^ 2)) = q11EdgeS004G030082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 2 q11EdgeS004G030082F01LogP2 q11EdgeS004G030082F01LogP3 q11EdgeS004G030082F01LogP2_exact hBridge19
theorem q11EdgeS004G030082F01LogP4_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F01LogP4 := by
  have hBridge1 : q11EdgeS004G030082F01LogP4 = N3.frac (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361) (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441) := rfl
  have hBridge2 : q11EdgeS004G030082F01LogP3 = N3.frac (286015886630652663716654513497486189670501956477916803482965048259121) (53697105169939067122648407394933994147096490907724658981177246518473093681) := rfl
  have hBridge3 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt4 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge8 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge10 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge9.trans hBridge8
  have hInt11 : (53697105169939067122648407394933994147096490907724658981177246518473093681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (286015886630652663716654513497486189670501956477916803482965048259121 : Int) * (65886542647852057351441 : Int) * (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 : Int) = (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361 : Int) * 53697105169939067122648407394933994147096490907724658981177246518473093681 * 3772682791650860274930961 := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogP3 * (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361) (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361 : Int) * 202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 = (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361 : Int) * 202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 := rfl
  have hBridge19 : (q11EdgeS004G030082F01LogP3 * (q11EdgeS004G030082F01LogY ^ 2)) = q11EdgeS004G030082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 3 q11EdgeS004G030082F01LogP3 q11EdgeS004G030082F01LogP4 q11EdgeS004G030082F01LogP3_exact hBridge19
theorem q11EdgeS004G030082F01LogP5_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F01LogP5 := by
  have hBridge1 : q11EdgeS004G030082F01LogP5 = N3.frac (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201) (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801) := rfl
  have hBridge2 : q11EdgeS004G030082F01LogP4 = N3.frac (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361) (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441) := rfl
  have hBridge3 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt4 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge8 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge10 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge9.trans hBridge8
  have hInt11 : (202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18844597912453715804244070357768785247070964501761326255919877234515832956214528387130743361 : Int) * (65886542647852057351441 : Int) * (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 : Int) = (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201 : Int) * 202582144636095561686112801439287598209943903503349554406446267393999943888194238081927558360357441 * 3772682791650860274930961 := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogP4 * (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201) (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201 : Int) * 764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 = (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201 : Int) * 764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 := rfl
  have hBridge19 : (q11EdgeS004G030082F01LogP4 * (q11EdgeS004G030082F01LogY ^ 2)) = q11EdgeS004G030082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 4 q11EdgeS004G030082F01LogP4 q11EdgeS004G030082F01LogP5 q11EdgeS004G030082F01LogP4_exact hBridge19
theorem q11EdgeS004G030082F01LogP6_exact : (q11EdgeS004G030082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F01LogP6 := by
  have hBridge1 : q11EdgeS004G030082F01LogP6 = N3.frac (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641) (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761) := rfl
  have hBridge2 : q11EdgeS004G030082F01LogP5 = N3.frac (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201) (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801) := rfl
  have hBridge3 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hInt4 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge8 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge10 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge9.trans hBridge8
  have hInt11 : (764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1241605404040505596936200755901664742762695262936603929792289913456074432009904040516333980798282147264559154533201 : Int) * (65886542647852057351441 : Int) * (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 : Int) = (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641 : Int) * 764278170964323353358629573196571793208925350098898095042665289711667334444071723051485256460090495431060427445915557630801 * 3772682791650860274930961 := rfl
  have hBridge15 : (q11EdgeS004G030082F01LogP5 * (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641) (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641 : Int) * 2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 = (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641 : Int) * 2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 := rfl
  have hBridge19 : (q11EdgeS004G030082F01LogP5 * (q11EdgeS004G030082F01LogY ^ 2)) = q11EdgeS004G030082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01LogY ^ 2) 5 q11EdgeS004G030082F01LogP5 q11EdgeS004G030082F01LogP6 q11EdgeS004G030082F01LogP5_exact hBridge19
def q11EdgeS004G030082F01LogPositive : QI := ⟨((2756178900321 : Rat) / 1099511627776), ((689044725085 : Rat) / 274877906944)⟩
theorem q11EdgeS004G030082F01LogPositive_exact : logPos q11EdgeS004G030082F01LogArgument q11EdgeS004G030082F01LogK = q11EdgeS004G030082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082F01LogArgument q11EdgeS004G030082F01LogK q11EdgeS004G030082F01LogDown q11EdgeS004G030082F01LogUp q11EdgeS004G030082F01LogY q11EdgeS004G030082F01LogH0 q11EdgeS004G030082F01LogP6 q11EdgeS004G030082F01LogPositive
    q11EdgeS004G030082F01LogDown_exact q11EdgeS004G030082F01LogUp_exact q11EdgeS004G030082F01LogY_exact q11EdgeS004G030082F01LogH0_exact q11EdgeS004G030082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F01LogDown = N3.frac (842827887255) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082F01LogUp = N3.frac (105353485907) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G030082F01LogY = N3.frac (-256683740521) (1942339515031) := rfl
  have hBridge7 : q11EdgeS004G030082F01LogH0 = N3.frac (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988) (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465) := rfl
  have hBridge8 : q11EdgeS004G030082F01LogP6 = N3.frac (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641) (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (842827887255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842827887254 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1942339515031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1942339515030 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-256683740521 : Int) * 1 < (0 : Int) * 1942339515031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256683740520 rfl
  have hBridge16 : q11EdgeS004G030082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082F01LogY) = N3.frac (256683740521) (1942339515031) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-256683740521) (1942339515031))
  have hInt18 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-256683740521 : Int) * (2663803734173378571010215839162882364411036554960775271300049974263617776793613263766392110069155166583101118561883154627890988 : Int) * (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) = (-683755106501430365547088015299889566680929472062197395071375405928215193469214722366636523541332696144903257700443272343626490673266324748 : Int) * 1942339515031 * 2648223862391380419387651471126121263468926338092681899322835228850927313848708520373396413634213566668624381100097407190725465 := rfl
  have hBridge22 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0) = N3.frac (-683755106501430365547088015299889566680929472062197395071375405928215193469214722366636523541332696144903257700443272343626490673266324748) (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-683755106501430365547088015299889566680929472062197395071375405928215193469214722366636523541332696144903257700443272343626490673266324748 : Int) * (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) = (-1367510213002860731094176030599779133361858944124394790142750811856430386938429444733273047082665392289806515400886544687252981346532649496 : Int) * 1 * 5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) = N3.frac (-1367510213002860731094176030599779133361858944124394790142750811856430386938429444733273047082665392289806515400886544687252981346532649496) (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5600501169798121161527698244232273593344853199540092884076028571479995232231157239481337278932356289570135480298541327351285824715114663407802322041504871937591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256683740521 : Int) * (81805087405118357140080769520676666912657240652698545976523863071021638082748646379088371993004207685863083564086885660261076472759692641 : Int) * (5600501169798121161527698244232273593344853199540092884076028571479995232231157239481337278932356289570135480298541327351285824715114663407802322041504871937591 : Int) = (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * 1942339515031 * 2883379103631496890653085354453095162076650255203049157018634843359204146185030844594438126719534255905734337266707753147892830861513923147002129761 := rfl
  have hBridge32 : ((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) = N3.frac (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961) (5600501169798121161527698244232273593344853199540092884076028571479995232231157239481337278932356289570135480298541327351285824715114663407802322041504871937591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1942339515031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-256683740521 : Int) * (-256683740521 : Int) * (3772682791650860274930961 : Int) = (65886542647852057351441 : Int) * 1942339515031 * 1942339515031 := rfl
  have hBridge37 : (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) = N3.frac (65886542647852057351441) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082F01LogY ^ 2) = (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogY) := pow_two q11EdgeS004G030082F01LogY
  have hBridge39 : (q11EdgeS004G030082F01LogY ^ 2) = N3.frac (65886542647852057351441) (3772682791650860274930961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3772682791650860274930961 - (65886542647852057351441 : Int) * 1) * (3772682791650860274930961 : Int) = (3706796249003008217579520 : Int) * 1 * 3772682791650860274930961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2)) = N3.frac (3706796249003008217579520) (3772682791650860274930961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5600501169798121161527698244232273593344853199540092884076028571479995232231157239481337278932356289570135480298541327351285824715114663407802322041504871937591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3772682791650860274930961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5502693408172929689165400118329918248146508825961277947806104614467394707656686641726051776392157203107634818442953319100567308248984181356731469647951555461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3706796249003008217579520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * 3772682791650860274930961 * (5502693408172929689165400118329918248146508825961277947806104614467394707656686641726051776392157203107634818442953319100567308248984181356731469647951555461120 : Int) = (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * 5600501169798121161527698244232273593344853199540092884076028571479995232231157239481337278932356289570135480298541327351285824715114663407802322041504871937591 * (3706796249003008217579520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))) = N3.frac (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961) (5502693408172929689165400118329918248146508825961277947806104614467394707656686641726051776392157203107634818442953319100567308248984181356731469647951555461120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5502693408172929689165400118329918248146508825961277947806104614467394707656686641726051776392157203107634818442953319100567308248984181356731469647951555461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * (2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 : Int) = (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * 1 * 5502693408172929689165400118329918248146508825961277947806104614467394707656686641726051776392157203107634818442953319100567308248984181356731469647951555461120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2)))) = N3.frac (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961) (2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G030082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G030082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G030082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((105353485907 : Int) * 1099511627776 - (842827887255 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G030082F01LogUp - q11EdgeS004G030082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (842827887255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (842827887255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (842827887255 : Int) = (1 : Int) * 1099511627776 * (842827887255 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082F01LogUp - q11EdgeS004G030082F01LogDown) / q11EdgeS004G030082F01LogDown) = N3.frac (1) (842827887255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (127112217728794675819720742733421111532184353879705520594321016594196817746869461423871796034658831391786364306032221671223104820551534589340496948867680931151872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1367510213002860731094176030599779133361858944124394790142750811856430386938429444733273047082665392289806515400886544687252981346532649496 : Int) * 2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 - (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * 5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415) * (127112217728794675819720742733421111532184353879705520594321016594196817746869461423871796034658831391786364306032221671223104820551534589340496948867680931151872 : Int) = (-33793878187852168938971693877739771399000379148845725849256764524612281633535244175791816067990755073656881663471353695629219632418795644625914131165447327368211 : Int) * 5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 * 2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) = N3.frac (-33793878187852168938971693877739771399000379148845725849256764524612281633535244175791816067990755073656881663471353695629219632418795644625914131165447327368211) (127112217728794675819720742733421111532184353879705520594321016594196817746869461423871796034658831391786364306032221671223104820551534589340496948867680931151872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (127112217728794675819720742733421111532184353879705520594321016594196817746869461423871796034658831391786364306032221671223104820551534589340496948867680931151872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33793878187852168938971693877739771399000379148845725849256764524612281633535244175791816067990755073656881663471353695629219632418795644625914131165447327368211 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 127112217728794675819720742733421111532184353879705520594321016594196817746869461423871796034658831391786364306032221671223104820551534589340496948867680931151872) * (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 : Int) = (151937495778032078162272845241693748019499793984370316229113154720073329062836148471823012249106027018860866861374857960393093476047435012246128622698436723190115938770343096273 : Int) * 127112217728794675819720742733421111532184353879705520594321016594196817746869461423871796034658831391786364306032221671223104820551534589340496948867680931151872 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogK : Rat) * L2.lo)) = N3.frac (151937495778032078162272845241693748019499793984370316229113154720073329062836148471823012249106027018860866861374857960393093476047435012246128622698436723190115938770343096273) (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1367510213002860731094176030599779133361858944124394790142750811856430386938429444733273047082665392289806515400886544687252981346532649496 : Int) * 2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 + (20998035828793125591438299892627375114147657330309126253872039826086652344008625473633905877180615672899273621497018033117449914449986870650157205961 : Int) * 5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415) * (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 : Int) = (-168969390929559752141956045365454362444608048441492411559681006293772525768024187496027095371134910853026963876477304065014475830793716362653676721586864007687073 : Int) * 5143749852570795523708040348417164074322331360269202501860867745710232058175532037567740373092593055312216666669865720149694231809161964415 * 2751346704086464844582700059164959124073254412980638973903052307233697353828343320863025888196078601553817409221476659550283654124492090678365734823975777730560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) = N3.frac (-168969390929559752141956045365454362444608048441492411559681006293772525768024187496027095371134910853026963876477304065014475830793716362653676721586864007687073) (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842827887255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-168969390929559752141956045365454362444608048441492411559681006293772525768024187496027095371134910853026963876477304065014475830793716362653676721586864007687073 : Int) * 842827887255 + (1 : Int) * 635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360) * (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 : Int) = (-168969390928805670438853021978180831532225749473964969586609427208921537186135959110493324976553451626162271804288625591538611715704498657692987448402282349341601 : Int) * 635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 * 842827887255 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogUp - q11EdgeS004G030082F01LogDown) / q11EdgeS004G030082F01LogDown)) = N3.frac (-168969390928805670438853021978180831532225749473964969586609427208921537186135959110493324976553451626162271804288625591538611715704498657692987448402282349341601) (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-168969390928805670438853021978180831532225749473964969586609427208921537186135959110493324976553451626162271804288625591538611715704498657692987448402282349341601 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360) * (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 : Int) = (151937495779029161278665714405692725583278724755714699649134028981141099199996133260751014770462391552342423985871443760034055479041030516898251626070246203789163021573816913967 : Int) * 635561088643973379098603713667105557660921769398527602971605082970984088734347307119358980173294156958931821530161108356115524102757672946702484744338404655759360 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogUp - q11EdgeS004G030082F01LogDown) / q11EdgeS004G030082F01LogDown)) + ((q11EdgeS004G030082F01LogK : Rat) * L2.hi)) = N3.frac (151937495779029161278665714405692725583278724755714699649134028981141099199996133260751014770462391552342423985871443760034055479041030516898251626070246203789163021573816913967) (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2756178900321 : Int) * 60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 ≤ (151937495778032078162272845241693748019499793984370316229113154720073329062836148471823012249106027018860866861374857960393093476047435012246128622698436723190115938770343096273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46528492170234376932847478280908560071449905756574303366273606497215726799269448486296045988378950070176363710995282777549719149624629036069898854196063095542285617130108878848 rfl
  have hInt115 : (151937495778032078162272845241693748019499793984370316229113154720073329062836148471823012249106027018860866861374857960393093476047435012246128622698436723190115938770343096273 : Int) * 1099511627776 < ((2756178900321 : Int)+1) * 60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14083336504460960276720899563625890236484070359465697832648081865953379563487977500886473940867395159824305914302369310245111563910457876724451268669461640457714382869891121151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogK : Rat) * L2.lo))) = N3.frac (2756178900321) 1099511627776 := root129_rdn_cert (2756178900321 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2756178900340 : Int)-1) * 60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 < (151937495779029161278665714405692725583278724755714699649134028981141099199996133260751014770462391552342423985871443760034055479041030516898251626070246203789163021573816913967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51820056358808751188128795829563484742316605690071648470928343319549473275263615041779258847886462360535247573318273475296344528965008657283775206623967455254040417257119547391 rfl
  have hInt119 : (151937495779029161278665714405692725583278724755714699649134028981141099199996133260751014770462391552342423985871443760034055479041030516898251626070246203789163021573816913967 : Int) * 1099511627776 ≤ (2756178900340 : Int) * 60611828674695337209568377844534450307933976116040001198921688363169106362757425987182519929246345230000669625297652087794830713535086912794350122865524736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8791772315886586021439582014970965565617370425968352727993345043619633087493810945403261081359882869465422051979378612498486184570078255510574916241557280745959582742880452608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogUp - q11EdgeS004G030082F01LogDown) / q11EdgeS004G030082F01LogDown)) + ((q11EdgeS004G030082F01LogK : Rat) * L2.hi))) = N3.frac (2756178900340) 1099511627776 := root129_rup_cert (2756178900340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082F01LogPositive.lo = N3.frac (2756178900321) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G030082F01LogPositive.hi = N3.frac (689044725085) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2756178900321 : Int) * 1099511627776 = (2756178900321 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogK : Rat) * L2.lo))) = q11EdgeS004G030082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2756178900340 : Int) * 274877906944 = (689044725085 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082F01LogY * q11EdgeS004G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082F01LogY) * q11EdgeS004G030082F01LogP6) / ((1 : Rat) - (q11EdgeS004G030082F01LogY ^ 2))))) + ((q11EdgeS004G030082F01LogUp - q11EdgeS004G030082F01LogDown) / q11EdgeS004G030082F01LogDown)) + ((q11EdgeS004G030082F01LogK : Rat) * L2.hi))) = q11EdgeS004G030082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082F01LogValue : QI := ⟨((2756178900321 : Rat) / 1099511627776), ((689044725085 : Rat) / 274877906944)⟩
theorem q11EdgeS004G030082F01LogValue_exact : logI q11EdgeS004G030082F01LogArgument = q11EdgeS004G030082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082F01LogArgument q11EdgeS004G030082F01LogK q11EdgeS004G030082F01LogPositive q11EdgeS004G030082F01LogValue q11EdgeS004G030082F01LogK_exact q11EdgeS004G030082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F01LogArgument = N3.frac (487711953008911163024691528853870453495100201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (487711953008911163024691528853870453495100201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487711953008911163024691528853870453495100200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F01LogPositive.lo = N3.frac (2756178900321) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082F01LogPositive.hi = N3.frac (689044725085) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G030082F01LogValue.lo = N3.frac (2756178900321) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082F01LogValue.hi = N3.frac (689044725085) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2756178900321 : Int) * 1099511627776 = (2756178900321 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082F01LogPositive.lo = q11EdgeS004G030082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (689044725085 : Int) * 274877906944 = (689044725085 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G030082F01LogPositive.hi = q11EdgeS004G030082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082F01AtanMagnitude : Rat := ((21294803655194604611149 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082F01AtanReduced : Rat := ((5851776678550000000000 : Rat) / 21294803655194604611149)
def q11EdgeS004G030082F01AtanRatio : Rat := ((2112303059005395388851 : Rat) / 91030991299328418444596)
def q11EdgeS004G030082F01AtanDown : Rat := ((25513308617 : Rat) / 1099511627776)
def q11EdgeS004G030082F01AtanUp : Rat := ((12756654309 : Rat) / 549755813888)
def q11EdgeS004G030082F01AtanIndex : Nat := 1
theorem q11EdgeS004G030082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082F01AtanArgument = q11EdgeS004G030082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082F01AtanArgument = N3.frac (21294803655194604611149) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (21294803655194604611149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21294803655194604611149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082F01AtanMagnitude = N3.frac (21294803655194604611149) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21294803655194604611149 : Int) * 5851776678550000000000 = (21294803655194604611149 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082F01AtanArgument = q11EdgeS004G030082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082F01AtanMagnitude = q11EdgeS004G030082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G030082F01AtanMagnitude = N3.frac (21294803655194604611149) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (1 : Int) * 5851776678550000000000 < (21294803655194604611149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15443026976644604611148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5851776678550000000000 * (21294803655194604611149 : Int) = (5851776678550000000000 : Int) * 1 * (21294803655194604611149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082F01AtanMagnitude) = N3.frac (5851776678550000000000) (21294803655194604611149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082F01AtanReduced = N3.frac (5851776678550000000000) (21294803655194604611149) := rfl
  have hInt14 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5851776678550000000000 : Int) * 21294803655194604611149 = (5851776678550000000000 : Int) * 21294803655194604611149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082F01AtanMagnitude) = q11EdgeS004G030082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082F01AtanIndex_exact : atIdx q11EdgeS004G030082F01AtanReduced = q11EdgeS004G030082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G030082F01AtanReduced = N3.frac (5851776678550000000000) (21294803655194604611149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (21294803655194604611149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21294803655194604611148 rfl
  have hInt12 : (1 : Int) * 21294803655194604611149 ≤ (5851776678550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25519409773205395388851 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (21294803655194604611149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21294803655194604611148 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5851776678550000000000 : Int) * 8 < (3 : Int) * 21294803655194604611149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17070197537183813833446 rfl
  have hBridge25 : q11EdgeS004G030082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G030082F01AtanIndex]
theorem q11EdgeS004G030082F01AtanRatio_exact : (q11EdgeS004G030082F01AtanReduced - (q11EdgeS004G030082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082F01AtanReduced * ((q11EdgeS004G030082F01AtanIndex : Rat) / 4)) = q11EdgeS004G030082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G030082F01AtanReduced = N3.frac (5851776678550000000000) (21294803655194604611149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G030082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G030082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85179214620778418444596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5851776678550000000000 : Int) * 4 - (1 : Int) * 21294803655194604611149) * (85179214620778418444596 : Int) = (2112303059005395388851 : Int) * 21294803655194604611149 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082F01AtanReduced - ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2112303059005395388851) (85179214620778418444596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5851776678550000000000 : Int) * (1 : Int) * (21294803655194604611149 : Int) = (1462944169637500000000 : Int) * 21294803655194604611149 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082F01AtanReduced * ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1462944169637500000000) (21294803655194604611149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 21294803655194604611149 + (1462944169637500000000 : Int) * 1) * (21294803655194604611149 : Int) = (22757747824832104611149 : Int) * 1 * 21294803655194604611149 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082F01AtanReduced * ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22757747824832104611149) (21294803655194604611149) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (85179214620778418444596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21294803655194604611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91030991299328418444596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22757747824832104611149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2112303059005395388851 : Int) * 21294803655194604611149 * (91030991299328418444596 : Int) = (2112303059005395388851 : Int) * 85179214620778418444596 * (22757747824832104611149 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082F01AtanReduced - ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F01AtanReduced * ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2112303059005395388851) (91030991299328418444596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082F01AtanRatio = N3.frac (2112303059005395388851) (91030991299328418444596) := rfl
  have hInt35 : (91030991299328418444596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (91030991299328418444596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2112303059005395388851 : Int) * 91030991299328418444596 = (2112303059005395388851 : Int) * 91030991299328418444596 := rfl
  have hBridge38 : ((q11EdgeS004G030082F01AtanReduced - ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082F01AtanReduced * ((q11EdgeS004G030082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082F01AtanDown_exact : rdn q11EdgeS004G030082F01AtanRatio = q11EdgeS004G030082F01AtanDown := by
  have hBridge1 : q11EdgeS004G030082F01AtanRatio = N3.frac (2112303059005395388851) (91030991299328418444596) := rfl
  have hInt2 : 0 < (91030991299328418444596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25513308617 : Int) * 91030991299328418444596 ≤ (2112303059005395388851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32038694946554628441644 rfl
  have hInt4 : (2112303059005395388851 : Int) * 1099511627776 < ((25513308617 : Int)+1) * 91030991299328418444596 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58992296352773790002951 rfl
  have hBridge5 : (rdn q11EdgeS004G030082F01AtanRatio) = N3.frac (25513308617) 1099511627776 := root129_rdn_cert (25513308617 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25513308617 : Int) * 1099511627776 = (25513308617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082F01AtanRatio) = q11EdgeS004G030082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082F01AtanUp_exact : rup q11EdgeS004G030082F01AtanRatio = q11EdgeS004G030082F01AtanUp := by
  have hBridge1 : q11EdgeS004G030082F01AtanRatio = N3.frac (2112303059005395388851) (91030991299328418444596) := rfl
  have hInt2 : 0 < (91030991299328418444596 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25513308618 : Int)-1) * 91030991299328418444596 < (2112303059005395388851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32038694946554628441643 rfl
  have hInt4 : (2112303059005395388851 : Int) * 1099511627776 ≤ (25513308618 : Int) * 91030991299328418444596 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58992296352773790002952 rfl
  have hBridge5 : (rup q11EdgeS004G030082F01AtanRatio) = N3.frac (25513308618) 1099511627776 := root129_rup_cert (25513308618 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082F01AtanUp = N3.frac (12756654309) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25513308618 : Int) * 549755813888 = (12756654309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082F01AtanRatio) = q11EdgeS004G030082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082F01AtanH0 : Rat := ((8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082F01AtanH1 : Rat := ((2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082F01AtanH2 : Rat := ((1223954302843595363816229302562386334352771471301656636095637360300696237813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082F01AtanH3 : Rat := ((144628095581794408840422773418310046985993239330719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082F01AtanH4 : Rat := ((13292325655511644343693735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082F01AtanP1 : Rat := ((650928916586286452689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082F01AtanP2 : Rat := ((423708454448196666572403914854651035330721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082F01AtanP3 : Rat := ((275804085202414561059560282368263491605533670565465625034758769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082F01AtanP4 : Rat := ((179528854370879549563573735579838258593009526228953311337714361875861315001846379841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082F01AtanP5 : Rat := ((116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082F01AtanP6 : Rat := ((76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082F01AtanH6_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 6 0 = q11EdgeS004G030082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082F01AtanH5_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 5 1 = q11EdgeS004G030082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-650928916586286452689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH6)) = q11EdgeS004G030082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F01AtanDown ^ 2) 5 0 q11EdgeS004G030082F01AtanH6 q11EdgeS004G030082F01AtanH5 q11EdgeS004G030082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_580854683e19206e : q11EdgeS004G030082F01AtanH4 = N3.frac (13292325655511644343693735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanH4_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 4 2 = q11EdgeS004G030082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH4 = N3.frac (13292325655511644343693735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_580854683e19206e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-650928916586286452689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-650928916586286452689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH5) = N3.frac (-650928916586286452689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-650928916586286452689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292325655511644343693735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH5)) = N3.frac (13292325655511644343693735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292325655511644343693735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292325655511644343693735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH5)) = q11EdgeS004G030082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F01AtanDown ^ 2) 4 1 q11EdgeS004G030082F01AtanH5 q11EdgeS004G030082F01AtanH4 q11EdgeS004G030082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5f22dc6e29e50de : q11EdgeS004G030082F01AtanH3 = N3.frac (144628095581794408840422773418310046985993239330719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanH3_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 3 3 = q11EdgeS004G030082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH3 = N3.frac (144628095581794408840422773418310046985993239330719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5f22dc6e29e50de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F01AtanH4 = N3.frac (13292325655511644343693735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_580854683e19206e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-650928916586286452689 : Int) * (13292325655511644343693735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8652359137854294534575002943138851420583203415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH4) = N3.frac (-8652359137854294534575002943138851420583203415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8652359137854294534575002943138851420583203415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144628095581794408840422773418310046985993239330719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH4)) = N3.frac (144628095581794408840422773418310046985993239330719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144628095581794408840422773418310046985993239330719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144628095581794408840422773418310046985993239330719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH4)) = q11EdgeS004G030082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F01AtanDown ^ 2) 3 2 q11EdgeS004G030082F01AtanH4 q11EdgeS004G030082F01AtanH3 q11EdgeS004G030082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1629968ced5d62a : q11EdgeS004G030082F01AtanH2 = N3.frac (1223954302843595363816229302562386334352771471301656636095637360300696237813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanH2_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 2 4 = q11EdgeS004G030082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH2 = N3.frac (1223954302843595363816229302562386334352771471301656636095637360300696237813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1629968ced5d62a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F01AtanH3 = N3.frac (144628095581794408840422773418310046985993239330719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5f22dc6e29e50de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-650928916586286452689 : Int) * (144628095581794408840422773418310046985993239330719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-94142609564995316999173090491239423134973846629460376527147439017853391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH3) = N3.frac (-94142609564995316999173090491239423134973846629460376527147439017853391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-94142609564995316999173090491239423134973846629460376527147439017853391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223954302843595363816229302562386334352771471301656636095637360300696237813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH3)) = N3.frac (1223954302843595363816229302562386334352771471301656636095637360300696237813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223954302843595363816229302562386334352771471301656636095637360300696237813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223954302843595363816229302562386334352771471301656636095637360300696237813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH3)) = q11EdgeS004G030082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F01AtanDown ^ 2) 2 3 q11EdgeS004G030082F01AtanH3 q11EdgeS004G030082F01AtanH2 q11EdgeS004G030082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ebcf5129822ca13 : q11EdgeS004G030082F01AtanH1 = N3.frac (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanH1_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 1 5 = q11EdgeS004G030082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH1 = N3.frac (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ebcf5129822ca13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F01AtanH2 = N3.frac (1223954302843595363816229302562386334352771471301656636095637360300696237813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1629968ced5d62a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-650928916586286452689 : Int) * (1223954302843595363816229302562386334352771471301656636095637360300696237813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-796707248301105074179133314559073622480581077496568749783267333895241419044129292352311717329157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH2) = N3.frac (-796707248301105074179133314559073622480581077496568749783267333895241419044129292352311717329157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-796707248301105074179133314559073622480581077496568749783267333895241419044129292352311717329157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH2)) = N3.frac (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH2)) = q11EdgeS004G030082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F01AtanDown ^ 2) 1 4 q11EdgeS004G030082F01AtanH2 q11EdgeS004G030082F01AtanH1 q11EdgeS004G030082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_318df5d3ae19f895 : q11EdgeS004G030082F01AtanH0 = N3.frac (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanH0_exact : hsum (-q11EdgeS004G030082F01AtanDown ^ 2) 0 6 = q11EdgeS004G030082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge8 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (-650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082F01AtanH0 = N3.frac (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_318df5d3ae19f895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082F01AtanH1 = N3.frac (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ebcf5129822ca13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-650928916586286452689 : Int) * (2466268319240350040092070937311273618743643142244437380539049789700768541857595705984168898694416123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1605365365054202699324375307619370492020174817813884189879155808858779935164680434445262575439847095404701700165718304747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH1) = N3.frac (-1605365365054202699324375307619370492020174817813884189879155808858779935164680434445262575439847095404701700165718304747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1605365365054202699324375307619370492020174817813884189879155808858779935164680434445262575439847095404701700165718304747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH1)) = N3.frac (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082F01AtanDown ^ 2)) * q11EdgeS004G030082F01AtanH1)) = q11EdgeS004G030082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082F01AtanDown ^ 2) 0 5 q11EdgeS004G030082F01AtanH1 q11EdgeS004G030082F01AtanH0 q11EdgeS004G030082F01AtanH1_exact hBridge33
theorem q11EdgeS004G030082F01AtanP0_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_47e17ad4a6f84ab5 : q11EdgeS004G030082F01AtanP1 = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanP1_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP1 = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47e17ad4a6f84ab5
  have hBridge2 : q11EdgeS004G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge10 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (650928916586286452689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01AtanP0 * (q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (650928916586286452689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (650928916586286452689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F01AtanP0 * (q11EdgeS004G030082F01AtanDown ^ 2)) = q11EdgeS004G030082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01AtanDown ^ 2) 0 q11EdgeS004G030082F01AtanP0 q11EdgeS004G030082F01AtanP1 q11EdgeS004G030082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca0b636f85cc3308 : q11EdgeS004G030082F01AtanP2 = N3.frac (423708454448196666572403914854651035330721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanP2_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP2 = N3.frac (423708454448196666572403914854651035330721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca0b636f85cc3308
  have hBridge2 : q11EdgeS004G030082F01AtanP1 = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47e17ad4a6f84ab5
  have hBridge3 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge10 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (650928916586286452689 : Int) * (650928916586286452689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (423708454448196666572403914854651035330721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01AtanP1 * (q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (423708454448196666572403914854651035330721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423708454448196666572403914854651035330721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (423708454448196666572403914854651035330721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F01AtanP1 * (q11EdgeS004G030082F01AtanDown ^ 2)) = q11EdgeS004G030082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01AtanDown ^ 2) 1 q11EdgeS004G030082F01AtanP1 q11EdgeS004G030082F01AtanP2 q11EdgeS004G030082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f917a0d9643729c0 : q11EdgeS004G030082F01AtanP3 = N3.frac (275804085202414561059560282368263491605533670565465625034758769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanP3_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP3 = N3.frac (275804085202414561059560282368263491605533670565465625034758769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f917a0d9643729c0
  have hBridge2 : q11EdgeS004G030082F01AtanP2 = N3.frac (423708454448196666572403914854651035330721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca0b636f85cc3308
  have hBridge3 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge10 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423708454448196666572403914854651035330721 : Int) * (650928916586286452689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (275804085202414561059560282368263491605533670565465625034758769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01AtanP2 * (q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (275804085202414561059560282368263491605533670565465625034758769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275804085202414561059560282368263491605533670565465625034758769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (275804085202414561059560282368263491605533670565465625034758769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F01AtanP2 * (q11EdgeS004G030082F01AtanDown ^ 2)) = q11EdgeS004G030082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01AtanDown ^ 2) 2 q11EdgeS004G030082F01AtanP2 q11EdgeS004G030082F01AtanP3 q11EdgeS004G030082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71616a0236e7f574 : q11EdgeS004G030082F01AtanP4 = N3.frac (179528854370879549563573735579838258593009526228953311337714361875861315001846379841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanP4_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP4 = N3.frac (179528854370879549563573735579838258593009526228953311337714361875861315001846379841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71616a0236e7f574
  have hBridge2 : q11EdgeS004G030082F01AtanP3 = N3.frac (275804085202414561059560282368263491605533670565465625034758769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f917a0d9643729c0
  have hBridge3 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge10 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (275804085202414561059560282368263491605533670565465625034758769 : Int) * (650928916586286452689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (179528854370879549563573735579838258593009526228953311337714361875861315001846379841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01AtanP3 * (q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (179528854370879549563573735579838258593009526228953311337714361875861315001846379841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179528854370879549563573735579838258593009526228953311337714361875861315001846379841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (179528854370879549563573735579838258593009526228953311337714361875861315001846379841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F01AtanP3 * (q11EdgeS004G030082F01AtanDown ^ 2)) = q11EdgeS004G030082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01AtanDown ^ 2) 3 q11EdgeS004G030082F01AtanP3 q11EdgeS004G030082F01AtanP4 q11EdgeS004G030082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d4e938a813b99d94 : q11EdgeS004G030082F01AtanP5 = N3.frac (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanP5_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP5 = N3.frac (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4e938a813b99d94
  have hBridge2 : q11EdgeS004G030082F01AtanP4 = N3.frac (179528854370879549563573735579838258593009526228953311337714361875861315001846379841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71616a0236e7f574
  have hBridge3 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge10 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179528854370879549563573735579838258593009526228953311337714361875861315001846379841 : Int) * (650928916586286452689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01AtanP4 * (q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F01AtanP4 * (q11EdgeS004G030082F01AtanDown ^ 2)) = q11EdgeS004G030082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01AtanDown ^ 2) 4 q11EdgeS004G030082F01AtanP4 q11EdgeS004G030082F01AtanP5 q11EdgeS004G030082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a7531dbf64001141 : q11EdgeS004G030082F01AtanP6 = N3.frac (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanP6_exact : (q11EdgeS004G030082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G030082F01AtanP6 = N3.frac (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a7531dbf64001141
  have hBridge2 : q11EdgeS004G030082F01AtanP5 = N3.frac (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4e938a813b99d94
  have hBridge3 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25513308617 : Int) * (25513308617 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (650928916586286452689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082F01AtanDown ^ 2) = (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanDown) := pow_two q11EdgeS004G030082F01AtanDown
  have hBridge10 : (q11EdgeS004G030082F01AtanDown ^ 2) = N3.frac (650928916586286452689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116860522671613822348408368681576552644067215264748774069226459643074890865814392177381715878296369842449 : Int) * (650928916586286452689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082F01AtanP5 * (q11EdgeS004G030082F01AtanDown ^ 2)) = N3.frac (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082F01AtanP5 * (q11EdgeS004G030082F01AtanDown ^ 2)) = q11EdgeS004G030082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082F01AtanDown ^ 2) 5 q11EdgeS004G030082F01AtanP5 q11EdgeS004G030082F01AtanP6 q11EdgeS004G030082F01AtanP5_exact hBridge19
def q11EdgeS004G030082F01AtanSeries : QI := ⟨((3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023 : Rat) / (45045 * 2 ^ 520)), ((3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082F01AtanShifted : QI := ⟨((3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082F01AtanPositive : QI := ⟨((19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082F01AtanValue : QI := ⟨((1432243206509 : Rat) / 1099511627776), ((1432243206511 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d9b3237d69fd299a : q11EdgeS004G030082F01AtanSeries.lo = N3.frac (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_999cb3ed8a6d3a89 : q11EdgeS004G030082F01AtanSeries.hi = N3.frac (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanSeries_exact : atser q11EdgeS004G030082F01AtanRatio = q11EdgeS004G030082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082F01AtanRatio q11EdgeS004G030082F01AtanDown q11EdgeS004G030082F01AtanUp q11EdgeS004G030082F01AtanH0 q11EdgeS004G030082F01AtanP6 q11EdgeS004G030082F01AtanSeries
    q11EdgeS004G030082F01AtanDown_exact q11EdgeS004G030082F01AtanUp_exact q11EdgeS004G030082F01AtanH0_exact q11EdgeS004G030082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F01AtanDown = N3.frac (25513308617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082F01AtanUp = N3.frac (12756654309) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082F01AtanH0 = N3.frac (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_318df5d3ae19f895
  have hBridge7 : q11EdgeS004G030082F01AtanP6 = N3.frac (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a7531dbf64001141
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25513308617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25513308617 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25513308617 : Int) * (8945890462206084060458435555682816774060410397335445587768355514604485230353190058957275886540237738829999789185404346243093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (228239264216140597289520552833141592520467610668894817753945014550678082374419273884633404910913361819320029119532160117633156213632381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanH0) = N3.frac (228239264216140597289520552833141592520467610668894817753945014550678082374419273884633404910913361819320029119532160117633156213632381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25513308617 : Int) * (76067893414340750648388962890775548503102407101109203776062599071792774360459458587306087921639241010454863074839422022395361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) = N3.frac (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) / (13 : Rat)) = N3.frac (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((228239264216140597289520552833141592520467610668894817753945014550678082374419273884633404910913361819320029119532160117633156213632381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanH0) - ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) / (13 : Rat))) = N3.frac (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((228239264216140597289520552833141592520467610668894817753945014550678082374419273884633404910913361819320029119532160117633156213632381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1940743640525137424891790464088917031437104094326171438957826847229786791729046968854671059787718068437377845176855741775279130782125737 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3587016414289589777581948729130505175007228956133486944854329771132398557293809210885833961311229180831566118756042387640453726955771432738494993936177671384433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanH0) + ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) / (13 : Rat))) = N3.frac (3587016414289589777581948729130505175007228956133486944854329771132398557293809210885833961311229180831566118756042387640453726955771432738494993936177671384433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12756654309 : Int) * 1099511627776 - (25513308617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G030082F01AtanUp - q11EdgeS004G030082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3587016414289589777581948729130505175007228956133486944854329771132398557293809210885833961311229180831566118756042387640453726955771432738494993936177671384433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanH0) + ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F01AtanUp - q11EdgeS004G030082F01AtanDown)) = N3.frac (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082F01AtanSeries.lo = N3.frac (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9b3237d69fd299a
  have hBridge52 : q11EdgeS004G030082F01AtanSeries.hi = N3.frac (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_999cb3ed8a6d3a89
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanH0) - ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) / (13 : Rat))) = q11EdgeS004G030082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanH0) + ((q11EdgeS004G030082F01AtanDown * q11EdgeS004G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G030082F01AtanUp - q11EdgeS004G030082F01AtanDown)) = q11EdgeS004G030082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8c3899d413939b89 : q11EdgeS004G030082F01AtanShifted.lo = N3.frac (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a290dfbe3057fb8 : q11EdgeS004G030082F01AtanShifted.hi = N3.frac (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanShifted_exact : atanS q11EdgeS004G030082F01AtanReduced = q11EdgeS004G030082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082F01AtanReduced q11EdgeS004G030082F01AtanRatio q11EdgeS004G030082F01AtanIndex q11EdgeS004G030082F01AtanSeries q11EdgeS004G030082F01AtanShifted
    q11EdgeS004G030082F01AtanIndex_exact q11EdgeS004G030082F01AtanRatio_exact q11EdgeS004G030082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082F01AtanSeries.lo = N3.frac (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9b3237d69fd299a
  have hBridge9 : q11EdgeS004G030082F01AtanSeries.hi = N3.frac (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_999cb3ed8a6d3a89
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3587016414289589777568499375701665972652728848217350749826470639758718189221831470834531538844546885337403248311713501426182698488695822447992309559857540027023 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G030082F01AtanSeries.lo) = N3.frac (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3587016414430208941030932599193089222223262132375932548190673396622849282540134080860970303669548369244061114596936791752817488284096886802968534747799512362353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G030082F01AtanSeries.hi) = N3.frac (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082F01AtanShifted.lo = N3.frac (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c3899d413939b89
  have hBridge21 : q11EdgeS004G030082F01AtanShifted.hi = N3.frac (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a290dfbe3057fb8
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G030082F01AtanSeries.lo) = q11EdgeS004G030082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G030082F01AtanSeries.hi) = q11EdgeS004G030082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7990d91cd29c022c : q11EdgeS004G030082F01AtanPositive.lo = N3.frac (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c40695f01c922cfd : q11EdgeS004G030082F01AtanPositive.hi = N3.frac (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082F01AtanPositive_exact : atanP q11EdgeS004G030082F01AtanMagnitude = q11EdgeS004G030082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082F01AtanMagnitude q11EdgeS004G030082F01AtanReduced q11EdgeS004G030082F01AtanShifted q11EdgeS004G030082F01AtanPositive
    q11EdgeS004G030082F01AtanReduced_exact q11EdgeS004G030082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F01AtanMagnitude = N3.frac (21294803655194604611149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (1 : Int) * 5851776678550000000000 < (21294803655194604611149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15443026976644604611148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082F01AtanShifted.lo = N3.frac (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c3899d413939b89
  have hBridge24 : q11EdgeS004G030082F01AtanShifted.hi = N3.frac (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a290dfbe3057fb8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3954291989109472721200918461865347237044592457400898262081706092107428648221792125310728519024429348353352545030480463897803614665342339934671591548227761844880117302752848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F01AtanShifted.hi) = N3.frac (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3954291989096062232712563012752263725293236999555858593441940880052309488000265386519696533024258745481026784637450439297241795384524323920070991769347717999143861933149378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F01AtanShifted.lo) = N3.frac (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082F01AtanPositive.lo = N3.frac (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7990d91cd29c022c
  have hBridge46 : q11EdgeS004G030082F01AtanPositive.hi = N3.frac (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c40695f01c922cfd
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082F01AtanShifted.hi) = q11EdgeS004G030082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082F01AtanShifted.lo) = q11EdgeS004G030082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082F01AtanValue_exact : atanI q11EdgeS004G030082F01AtanArgument = q11EdgeS004G030082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082F01AtanArgument q11EdgeS004G030082F01AtanMagnitude q11EdgeS004G030082F01AtanPositive q11EdgeS004G030082F01AtanValue
    q11EdgeS004G030082F01AtanMagnitude_exact q11EdgeS004G030082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F01AtanArgument = N3.frac (21294803655194604611149) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (21294803655194604611149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21294803655194604611149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082F01AtanPositive.lo = N3.frac (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7990d91cd29c022c
  have hBridge10 : q11EdgeS004G030082F01AtanPositive.hi = N3.frac (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c40695f01c922cfd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1432243206509 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11698533681649571084074861473610093711315978129364478946797723287170750477439366111546080688190655145414783436497922132364168718342748143972896617596273884872957197164899991552 rfl
  have hInt13 : (19207080989351024208772050166000051219884840356531028295806076234565188505962909527297877428675458003133324280967372630512425600794389755472432180430387182298604802429393164127 : Int) * 1099511627776 < ((1432243206509 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3046454311618599969399551515749826669843885967036506397429762680418284208465490420925609442691380130471385632154672207496850413768192609035821734930070307127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G030082F01AtanPositive.lo) = N3.frac (1432243206509) 1099511627776 := root129_rdn_cert (1432243206509 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1432243206511 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11698533796545838256285748414089720191223450399477604349316057303608143022890940345542881982571252864425911705377652881866087515602115574134377231934206298013317128443444330495 rfl
  have hInt17 : (19207080989364434697334130555079475586903567879322867566351640767102312592905573695926854588105152888668008492014812831492418265418470743186337875869821929909384649561628354721 : Int) * 1099511627776 ≤ (1432243206511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3046454196722332797188664575270200189936413696923380994911428663980891663013916186928808148310782411460257363274941457994931616508825178874341120592137893986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G030082F01AtanPositive.hi) = N3.frac (1432243206511) 1099511627776 := root129_rup_cert (1432243206511 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082F01AtanValue.lo = N3.frac (1432243206509) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G030082F01AtanValue.hi = N3.frac (1432243206511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1432243206509 : Int) * 1099511627776 = (1432243206509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082F01AtanPositive.lo) = q11EdgeS004G030082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1432243206511 : Int) * 1099511627776 = (1432243206511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082F01AtanPositive.hi) = q11EdgeS004G030082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082F01 : EV := ⟨⟨((70931882947 : Rat) / 34359738368), ((2269820254339 : Rat) / 1099511627776)⟩, ⟨((2756178900321 : Rat) / 2199023255552), ((689044725085 : Rat) / 549755813888)⟩, ⟨((1432243206509 : Rat) / 1099511627776), ((1432243206511 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082F01AtU_exact : edge q11EdgeS004G030082F01U q11EdgeS004G030082Y = q11EdgeS004G030082F01 := by
  refine q11Edge082_exact q11EdgeS004G030082F01U q11EdgeS004G030082Y q11EdgeS004G030082F01LogArgument q11EdgeS004G030082F01AtanArgument q11EdgeS004G030082F01LogValue q11EdgeS004G030082F01AtanValue q11EdgeS004G030082F01
    q11EdgeS004G030082F01LogArgument_exact q11EdgeS004G030082F01AtanArgument_exact q11EdgeS004G030082F01LogValue_exact q11EdgeS004G030082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082F01U = N3.frac (21294803655194604611149) (6305973962953478005000) := rfl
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
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (21294803655194604611149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21294803655194604611149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082F01LogValue.lo = N3.frac (2756178900321) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082F01LogValue.hi = N3.frac (689044725085) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2756178900321 : Int) * (2199023255552 : Int) = (2756178900321 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) = N3.frac (2756178900321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (689044725085 : Int) * (549755813888 : Int) = (689044725085 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) = N3.frac (689044725085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082F01AtanValue.lo = N3.frac (1432243206509) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082F01AtanValue.hi = N3.frac (1432243206511) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2756178900321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (557155644769 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) - (1 : Rat)) = N3.frac (557155644769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21294803655194604611149 : Int) * (557155644769 : Int) * (13866983393440104243676326133760000 : Int) = (11864520060739207888294741620929581 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) - (1 : Rat))) = N3.frac (11864520060739207888294741620929581) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (1432243206509 : Int) * (10833580776125081440372129792 : Int) = (13095574052907871501065546875 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.lo) = N3.frac (13095574052907871501065546875) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((11864520060739207888294741620929581 : Int) * 10833580776125081440372129792 + (13095574052907871501065546875 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (28626854848461283409658641620929581 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.lo)) = N3.frac (28626854848461283409658641620929581) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((689044725085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (139288911197 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) - (1 : Rat)) = N3.frac (139288911197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21294803655194604611149 : Int) * (139288911197 : Int) * (3466745848360026060919081533440000 : Int) = (2966130015285952289435859777135353 : Int) * 6305973962953478005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) - (1 : Rat))) = N3.frac (2966130015285952289435859777135353) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (1432243206511 : Int) * (10833580776125081440372129792 : Int) = (13095574052926158303186015625 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.hi) = N3.frac (13095574052926158303186015625) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2966130015285952289435859777135353 : Int) * 10833580776125081440372129792 + (13095574052926158303186015625 : Int) * 3466745848360026060919081533440000) * (3466745848360026060919081533440000 : Int) = (7156713712222322946455384777135353 : Int) * 3466745848360026060919081533440000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.hi)) = N3.frac (7156713712222322946455384777135353) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2269820254304 : Int) * 13866983393440104243676326133760000 ≤ (28626854848461283409658641620929581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11381230894168320337742435876601856 rfl
  have hInt80 : (28626854848461283409658641620929581 : Int) * 1099511627776 < ((2269820254304 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2485752499271783905933890257158143 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.lo))) = N3.frac (2269820254304) 1099511627776 := root129_rdn_cert (2269820254304 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3466745848360026060919081533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2269820254339 : Int)-1) * 3466745848360026060919081533440000 < (7156713712222322946455384777135353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625995473458677398363111243644927 rfl
  have hInt84 : (7156713712222322946455384777135353 : Int) * 1099511627776 ≤ (2269820254339 : Int) * 3466745848360026060919081533440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840750374901348662555970289795072 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.hi))) = N3.frac (2269820254339) 1099511627776 := root129_rup_cert (2269820254339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082F01.g.lo = N3.frac (70931882947) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2269820254304 : Int) * 34359738368 = (70931882947 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.lo))) = q11EdgeS004G030082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082F01.g.hi = N3.frac (2269820254339) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2269820254339 : Int) * 1099511627776 = (2269820254339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082F01AtanValue.hi))) = q11EdgeS004G030082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082F01.l.lo = N3.frac (2756178900321) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2756178900321 : Int) * 2199023255552 = (2756178900321 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.lo) = q11EdgeS004G030082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082F01.l.hi = N3.frac (689044725085) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (689044725085 : Int) * 549755813888 = (689044725085 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082F01LogValue.hi) = q11EdgeS004G030082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082F01.a.lo = N3.frac (1432243206509) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1432243206509 : Int) * 1099511627776 = (1432243206509 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082F01AtanValue.lo = q11EdgeS004G030082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082F01.a.hi = N3.frac (1432243206511) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1432243206511 : Int) * 1099511627776 = (1432243206511 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082F01AtanValue.hi = q11EdgeS004G030082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082F01_exact : edge (q11EdgeS004G030082X + frequencyEdge 1) q11EdgeS004G030082Y = q11EdgeS004G030082F01 := by
  rw [q11EdgeS004G030082F01U_exact]
  exact q11EdgeS004G030082F01AtU_exact

end Li2Lean.P0.Q11Data
end
