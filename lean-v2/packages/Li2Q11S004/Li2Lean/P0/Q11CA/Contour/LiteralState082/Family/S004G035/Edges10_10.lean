/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G035.Coordinates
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
def q11EdgeS004G035082F01U : Rat := ((3420286396404537829 : Rat) / 1054187765894605000)
def q11EdgeS004G035082F01LogArgument : Rat := ((12816572266342359657946424423092033241 : Rat) / 1111311845761858516815968106025000000)
def q11EdgeS004G035082F01AtanArgument : Rat := ((3420286396404537829 : Rat) / 1057456019375000000)
theorem q11EdgeS004G035082F01U_exact : q11EdgeS004G035082X + frequencyEdge 1 = q11EdgeS004G035082F01U := by
  have hBridge1 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1839004747562630329 : Int) * 2 + (3 : Int) * 1054187765894605000) * (1054187765894605000 : Int) = (3420286396404537829 : Int) * 1054187765894605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G035082X + frequencyEdge 1) = N3.frac (3420286396404537829) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082F01U = N3.frac (3420286396404537829) (1054187765894605000) := rfl
  have hInt9 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3420286396404537829 : Int) * 1054187765894605000 = (3420286396404537829 : Int) * 1054187765894605000 := rfl
  have hBridge12 : (q11EdgeS004G035082X + frequencyEdge 1) = q11EdgeS004G035082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G035082F01LogArgument_exact : q11EdgeS004G035082F01U ^ 2 + q11EdgeS004G035082Y ^ 2 = q11EdgeS004G035082F01LogArgument := by
  have hBridge1 : q11EdgeS004G035082F01U = N3.frac (3420286396404537829) (1054187765894605000) := rfl
  have hInt2 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3420286396404537829 : Int) * (3420286396404537829 : Int) * (1111311845761858516815968106025000000 : Int) = (11698359033429939282555799423092033241 : Int) * 1054187765894605000 * 1054187765894605000 := rfl
  have hBridge6 : (q11EdgeS004G035082F01U * q11EdgeS004G035082F01U) = N3.frac (11698359033429939282555799423092033241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01U ^ 2) = (q11EdgeS004G035082F01U * q11EdgeS004G035082F01U) := pow_two q11EdgeS004G035082F01U
  have hBridge8 : (q11EdgeS004G035082F01U ^ 2) = N3.frac (11698359033429939282555799423092033241) (1111311845761858516815968106025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt10 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211491203875000 : Int) * (211491203875000 : Int) * (44452473830474340672638724241 : Int) = (44728529316496815015625000000 : Int) * 210837553178921 * 210837553178921 := rfl
  have hBridge14 : (q11EdgeS004G035082Y * q11EdgeS004G035082Y) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G035082Y ^ 2) = (q11EdgeS004G035082Y * q11EdgeS004G035082Y) := pow_two q11EdgeS004G035082Y
  have hBridge16 : (q11EdgeS004G035082Y ^ 2) = N3.frac (44728529316496815015625000000) (44452473830474340672638724241) := hBridge15.trans hBridge14
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44452473830474340672638724241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11698359033429939282555799423092033241 : Int) * 44452473830474340672638724241 + (44728529316496815015625000000 : Int) * 1111311845761858516815968106025000000) * (1111311845761858516815968106025000000 : Int) = (12816572266342359657946424423092033241 : Int) * 1111311845761858516815968106025000000 * 44452473830474340672638724241 := rfl
  have hBridge21 : ((q11EdgeS004G035082F01U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = N3.frac (12816572266342359657946424423092033241) (1111311845761858516815968106025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G035082F01LogArgument = N3.frac (12816572266342359657946424423092033241) (1111311845761858516815968106025000000) := rfl
  have hInt23 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12816572266342359657946424423092033241 : Int) * 1111311845761858516815968106025000000 = (12816572266342359657946424423092033241 : Int) * 1111311845761858516815968106025000000 := rfl
  have hBridge26 : ((q11EdgeS004G035082F01U ^ 2) + (q11EdgeS004G035082Y ^ 2)) = q11EdgeS004G035082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G035082F01AtanArgument_exact : q11EdgeS004G035082F01U / q11EdgeS004G035082Y = q11EdgeS004G035082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G035082F01U = N3.frac (3420286396404537829) (1054187765894605000) := rfl
  have hBridge2 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
  have hInt3 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211491203875000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3420286396404537829 : Int) * 210837553178921 * (1057456019375000000 : Int) = (3420286396404537829 : Int) * 1054187765894605000 * (211491203875000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G035082F01U / q11EdgeS004G035082Y) = N3.frac (3420286396404537829) (1057456019375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G035082F01AtanArgument = N3.frac (3420286396404537829) (1057456019375000000) := rfl
  have hInt10 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420286396404537829 : Int) * 1057456019375000000 = (3420286396404537829 : Int) * 1057456019375000000 := rfl
  have hBridge13 : (q11EdgeS004G035082F01U / q11EdgeS004G035082Y) = q11EdgeS004G035082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G035082F01LogK : Int := 4
def q11EdgeS004G035082F01LogDown : Rat := ((792530146287 : Rat) / 1099511627776)
def q11EdgeS004G035082F01LogUp : Rat := ((49533134143 : Rat) / 68719476736)
def q11EdgeS004G035082F01LogY : Rat := ((-306981481489 : Rat) / 1892041774063)
theorem q11EdgeS004G035082F01LogK_exact : logRed q11EdgeS004G035082F01LogArgument = q11EdgeS004G035082F01LogK := by
  have hBridge1 : q11EdgeS004G035082F01LogArgument = N3.frac (12816572266342359657946424423092033241) (1111311845761858516815968106025000000) := rfl
  have hInt2 : (1111311845761858516815968106025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (248481604176931661195374949161000361 : Int) * 12816572266342359657946424423092033241 + (-2865696472988701833111497829631738041 : Int) * 1111311845761858516815968106025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G035082F01LogArgument.num = (12816572266342359657946424423092033241 : Int) ∧ q11EdgeS004G035082F01LogArgument.den = (1111311845761858516815968106025000000 : Nat) := N3.canonical hInt2 (248481604176931661195374949161000361) (-2865696472988701833111497829631738041) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12816572266342359657946424423092033241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12816572266342359657946424423092033241 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12816572266342359657946424423092033241 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1111311845761858516815968106025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1111311845761858516815968106025000000 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1111311845761858516815968106025000000 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17780989532189736269055489696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12816572266342359657946424423092033241 : Int) * 1 * (17780989532189736269055489696400000000 : Int) = (12816572266342359657946424423092033241 : Int) * 1111311845761858516815968106025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G035082F01LogArgument / pow2z (4 : Int)) = N3.frac (12816572266342359657946424423092033241) (17780989532189736269055489696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17780989532189736269055489696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17780989532189736269055489696399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12816572266342359657946424423092033241 : Int) * 3 ≤ (4 : Int) * 17780989532189736269055489696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32674241329731866102382685516323900277 rfl
  have hBridge42 : (q11EdgeS004G035082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (17780989532189736269055489696400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17780989532189736269055489696399999999 rfl
  have hInt45 : (2 : Int) * 17780989532189736269055489696400000000 ≤ (12816572266342359657946424423092033241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2887737734647606435728293876476099723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G035082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 119 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G035082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G035082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12816572266342359657946424423092033241 : Int) - (Nat.log2 1111311845761858516815968106025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G035082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G035082F01LogDown_exact : rdn (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK) = q11EdgeS004G035082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogArgument = N3.frac (12816572266342359657946424423092033241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17780989532189736269055489696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12816572266342359657946424423092033241 : Int) * 1 * (17780989532189736269055489696400000000 : Int) = (12816572266342359657946424423092033241 : Int) * 1111311845761858516815968106025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK) = N3.frac (12816572266342359657946424423092033241) (17780989532189736269055489696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17780989532189736269055489696400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792530146287 : Int) * 17780989532189736269055489696400000000 ≤ (12816572266342359657946424423092033241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877904455010850424569974602610902016 rfl
  have hInt18 : (12816572266342359657946424423092033241 : Int) * 1099511627776 < ((792530146287 : Int)+1) * 17780989532189736269055489696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16903085077178885844485515093789097983 rfl
  have hBridge19 : (rdn (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK)) = N3.frac (792530146287) 1099511627776 := root129_rdn_cert (792530146287 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F01LogDown = N3.frac (792530146287) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792530146287 : Int) * 1099511627776 = (792530146287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK)) = q11EdgeS004G035082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F01LogUp_exact : rup (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK) = q11EdgeS004G035082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogArgument = N3.frac (12816572266342359657946424423092033241) (1111311845761858516815968106025000000) := rfl
  have hInt10 : (1111311845761858516815968106025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17780989532189736269055489696400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12816572266342359657946424423092033241 : Int) * 1 * (17780989532189736269055489696400000000 : Int) = (12816572266342359657946424423092033241 : Int) * 1111311845761858516815968106025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK) = N3.frac (12816572266342359657946424423092033241) (17780989532189736269055489696400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17780989532189736269055489696400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792530146288 : Int)-1) * 17780989532189736269055489696400000000 < (12816572266342359657946424423092033241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 877904455010850424569974602610902015 rfl
  have hInt18 : (12816572266342359657946424423092033241 : Int) * 1099511627776 ≤ (792530146288 : Int) * 17780989532189736269055489696400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16903085077178885844485515093789097984 rfl
  have hBridge19 : (rup (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK)) = N3.frac (792530146288) 1099511627776 := root129_rup_cert (792530146288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G035082F01LogUp = N3.frac (49533134143) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792530146288 : Int) * 68719476736 = (49533134143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G035082F01LogArgument / pow2z q11EdgeS004G035082F01LogK)) = q11EdgeS004G035082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G035082F01LogY_exact : logCoordinate q11EdgeS004G035082F01LogDown = q11EdgeS004G035082F01LogY := by
  have hBridge1 : q11EdgeS004G035082F01LogDown = N3.frac (792530146287) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792530146287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306981481489 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G035082F01LogDown - (1 : Rat)) = N3.frac (-306981481489) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792530146287 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892041774063 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G035082F01LogDown + (1 : Rat)) = N3.frac (1892041774063) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306981481489 : Int) * 1099511627776 * (1892041774063 : Int) = (-306981481489 : Int) * 1099511627776 * (1892041774063 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G035082F01LogDown - (1 : Rat)) / (q11EdgeS004G035082F01LogDown + (1 : Rat))) = N3.frac (-306981481489) (1892041774063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G035082F01LogDown = ((q11EdgeS004G035082F01LogDown - (1 : Rat)) / (q11EdgeS004G035082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G035082F01LogDown = N3.frac (-306981481489) (1892041774063) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt23 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306981481489 : Int) * 1892041774063 = (-306981481489 : Int) * 1892041774063 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G035082F01LogDown = q11EdgeS004G035082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G035082F01LogH0 : Rat := ((293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876 : Rat) / 291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255)
def q11EdgeS004G035082F01LogH1 : Rat := ((27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501 : Rat) / 81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895)
def q11EdgeS004G035082F01LogH2 : Rat := ((4628896761131449172518392434827556401422179947729798487915153042784507699616 : Rat) / 22708556272895209429761581171884097127202525105814952083611089610953861133455)
def q11EdgeS004G035082F01LogH3 : Rat := ((185033317526169603278006477932466180622496884943385 : Rat) / 1268697482634932624010849904771878065950899593231139)
def q11EdgeS004G035082F01LogH4 : Rat := ((40226181492588738981721748 : Rat) / 354402385405146969613268931)
def q11EdgeS004G035082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F01LogP1 : Rat := ((94237629977181249657121 : Rat) / 3579822074799464339527969)
def q11EdgeS004G035082F01LogP2 : Rat := ((8880730903716130096771486693670640480066008641 : Rat) / 12815126087221541656675251563352303696473733264961)
def q11EdgeS004G035082F01LogP3 : Rat := ((836899032831319111737226982407069825981375384393759058158628273182561 : Rat) / 45875871258374160464164810448250701267075808294575660774971898203947194209)
def q11EdgeS004G035082F01LogP4 : Rat := ((78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881 : Rat) / 164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521)
def q11EdgeS004G035082F01LogP5 : Rat := ((7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601 : Rat) / 587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849)
def q11EdgeS004G035082F01LogP6 : Rat := ((700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721 : Rat) / 2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681)
theorem q11EdgeS004G035082F01LogH6_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 6 0 = q11EdgeS004G035082F01LogH6 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G035082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G035082F01LogH5_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 5 1 = q11EdgeS004G035082F01LogH5 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94237629977181249657121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3579822074799464339527969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH6)) = q11EdgeS004G035082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 5 0 q11EdgeS004G035082F01LogH6 q11EdgeS004G035082F01LogH5 q11EdgeS004G035082F01LogH6_exact hBridge32
theorem q11EdgeS004G035082F01LogH4_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 4 2 = q11EdgeS004G035082F01LogH4 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH4 = N3.frac (40226181492588738981721748) (354402385405146969613268931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39378042822794107734807659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94237629977181249657121 : Int) * (1 : Int) * (39378042822794107734807659 : Int) = (94237629977181249657121 : Int) * 3579822074799464339527969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH5) = N3.frac (94237629977181249657121) (39378042822794107734807659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39378042822794107734807659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354402385405146969613268931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39378042822794107734807659 + (94237629977181249657121 : Int) * 9) * (354402385405146969613268931 : Int) = (40226181492588738981721748 : Int) * 9 * 39378042822794107734807659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH5)) = N3.frac (40226181492588738981721748) (354402385405146969613268931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354402385405146969613268931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354402385405146969613268931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40226181492588738981721748 : Int) * 354402385405146969613268931 = (40226181492588738981721748 : Int) * 354402385405146969613268931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH5)) = q11EdgeS004G035082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 4 1 q11EdgeS004G035082F01LogH5 q11EdgeS004G035082F01LogH4 q11EdgeS004G035082F01LogH5_exact hBridge32
theorem q11EdgeS004G035082F01LogH3_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 3 3 = q11EdgeS004G035082F01LogH3 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH3 = N3.frac (185033317526169603278006477932466180622496884943385) (1268697482634932624010849904771878065950899593231139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F01LogH4 = N3.frac (40226181492588738981721748) (354402385405146969613268931) := rfl
  have hInt19 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354402385405146969613268931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1268697482634932624010849904771878065950899593231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94237629977181249657121 : Int) * (40226181492588738981721748 : Int) * (1268697482634932624010849904771878065950899593231139 : Int) = (3790820006893514133599348679340742629511228767508 : Int) * 3579822074799464339527969 * 354402385405146969613268931 := rfl
  have hBridge23 : ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH4) = N3.frac (3790820006893514133599348679340742629511228767508) (1268697482634932624010849904771878065950899593231139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1268697482634932624010849904771878065950899593231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1268697482634932624010849904771878065950899593231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1268697482634932624010849904771878065950899593231139 + (3790820006893514133599348679340742629511228767508 : Int) * 7) * (1268697482634932624010849904771878065950899593231139 : Int) = (185033317526169603278006477932466180622496884943385 : Int) * 7 * 1268697482634932624010849904771878065950899593231139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH4)) = N3.frac (185033317526169603278006477932466180622496884943385) (1268697482634932624010849904771878065950899593231139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1268697482634932624010849904771878065950899593231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268697482634932624010849904771878065950899593231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185033317526169603278006477932466180622496884943385 : Int) * 1268697482634932624010849904771878065950899593231139 = (185033317526169603278006477932466180622496884943385 : Int) * 1268697482634932624010849904771878065950899593231139 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH4)) = q11EdgeS004G035082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 3 2 q11EdgeS004G035082F01LogH4 q11EdgeS004G035082F01LogH3 q11EdgeS004G035082F01LogH4_exact hBridge32
theorem q11EdgeS004G035082F01LogH2_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 2 4 = q11EdgeS004G035082F01LogH2 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH2 = N3.frac (4628896761131449172518392434827556401422179947729798487915153042784507699616) (22708556272895209429761581171884097127202525105814952083611089610953861133455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F01LogH3 = N3.frac (185033317526169603278006477932466180622496884943385) (1268697482634932624010849904771878065950899593231139) := rfl
  have hInt19 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1268697482634932624010849904771878065950899593231139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4541711254579041885952316234376819425440505021162990416722217922190772226691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94237629977181249657121 : Int) * (185033317526169603278006477932466180622496884943385 : Int) * (4541711254579041885952316234376819425440505021162990416722217922190772226691 : Int) = (17437101310481457313215240090147395196334985313361614238587024118747094585 : Int) * 3579822074799464339527969 * 1268697482634932624010849904771878065950899593231139 := rfl
  have hBridge23 : ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH3) = N3.frac (17437101310481457313215240090147395196334985313361614238587024118747094585) (4541711254579041885952316234376819425440505021162990416722217922190772226691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4541711254579041885952316234376819425440505021162990416722217922190772226691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22708556272895209429761581171884097127202525105814952083611089610953861133455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4541711254579041885952316234376819425440505021162990416722217922190772226691 + (17437101310481457313215240090147395196334985313361614238587024118747094585 : Int) * 5) * (22708556272895209429761581171884097127202525105814952083611089610953861133455 : Int) = (4628896761131449172518392434827556401422179947729798487915153042784507699616 : Int) * 5 * 4541711254579041885952316234376819425440505021162990416722217922190772226691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH3)) = N3.frac (4628896761131449172518392434827556401422179947729798487915153042784507699616) (22708556272895209429761581171884097127202525105814952083611089610953861133455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22708556272895209429761581171884097127202525105814952083611089610953861133455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22708556272895209429761581171884097127202525105814952083611089610953861133455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4628896761131449172518392434827556401422179947729798487915153042784507699616 : Int) * 22708556272895209429761581171884097127202525105814952083611089610953861133455 = (4628896761131449172518392434827556401422179947729798487915153042784507699616 : Int) * 22708556272895209429761581171884097127202525105814952083611089610953861133455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH3)) = q11EdgeS004G035082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 2 3 q11EdgeS004G035082F01LogH3 q11EdgeS004G035082F01LogH2 q11EdgeS004G035082F01LogH3_exact hBridge32
theorem q11EdgeS004G035082F01LogH1_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 1 5 = q11EdgeS004G035082F01LogH1 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH1 = N3.frac (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501) (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F01LogH2 = N3.frac (4628896761131449172518392434827556401422179947729798487915153042784507699616) (22708556272895209429761581171884097127202525105814952083611089610953861133455) := rfl
  have hInt19 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22708556272895209429761581171884097127202525105814952083611089610953861133455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94237629977181249657121 : Int) * (4628896761131449172518392434827556401422179947729798487915153042784507699616 : Int) * (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) = (436216260178078248928374686102684145765199685411390009833212686295541132095665004852478184463365536 : Int) * 3579822074799464339527969 * 22708556272895209429761581171884097127202525105814952083611089610953861133455 := rfl
  have hBridge23 : ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH2) = N3.frac (436216260178078248928374686102684145765199685411390009833212686295541132095665004852478184463365536) (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 + (436216260178078248928374686102684145765199685411390009833212686295541132095665004852478184463365536 : Int) * 3) * (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) = (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501 : Int) * 3 * 81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH2)) = N3.frac (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501) (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501 : Int) * 81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 = (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501 : Int) * 81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH2)) = q11EdgeS004G035082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 1 4 q11EdgeS004G035082F01LogH2 q11EdgeS004G035082F01LogH1 q11EdgeS004G035082F01LogH2_exact hBridge32
theorem q11EdgeS004G035082F01LogH0_exact : hsum (q11EdgeS004G035082F01LogY ^ 2) 0 6 = q11EdgeS004G035082F01LogH0 := by
  have hBridge1 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt2 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge6 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge8 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G035082F01LogH0 = N3.frac (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876) (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G035082F01LogH1 = N3.frac (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501) (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895) := rfl
  have hInt19 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94237629977181249657121 : Int) * (27533746604356784764880823621478883916470713880906320595555385326934718200960974340529508674468066501 : Int) * (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) = (2594715024386845380893566166227312817923124835666689564179835039085995259563999377880086367286056450764697032737370076203621 : Int) * 3579822074799464339527969 * 81292591032536119547857346806128599312116542586484791757166517921917531206595928007031091470014102895 := rfl
  have hBridge23 : ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH1) = N3.frac (2594715024386845380893566166227312817923124835666689564179835039085995259563999377880086367286056450764697032737370076203621) (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 + (2594715024386845380893566166227312817923124835666689564179835039085995259563999377880086367286056450764697032737370076203621 : Int) * 1) * (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) = (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876 : Int) * 1 * 291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH1)) = N3.frac (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876) (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876 : Int) * 291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 = (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876 : Int) * 291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G035082F01LogY ^ 2) * q11EdgeS004G035082F01LogH1)) = q11EdgeS004G035082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 0 5 q11EdgeS004G035082F01LogH1 q11EdgeS004G035082F01LogH0 q11EdgeS004G035082F01LogH1_exact hBridge32
theorem q11EdgeS004G035082F01LogP0_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F01LogP0 := by
  have hBridge1 : q11EdgeS004G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G035082F01LogP1_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F01LogP1 := by
  have hBridge1 : q11EdgeS004G035082F01LogP1 = N3.frac (94237629977181249657121) (3579822074799464339527969) := rfl
  have hBridge2 : q11EdgeS004G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt4 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge8 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge10 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94237629977181249657121 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1 * 3579822074799464339527969 := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogP0 * (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94237629977181249657121 : Int) * 3579822074799464339527969 = (94237629977181249657121 : Int) * 3579822074799464339527969 := rfl
  have hBridge19 : (q11EdgeS004G035082F01LogP0 * (q11EdgeS004G035082F01LogY ^ 2)) = q11EdgeS004G035082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 0 q11EdgeS004G035082F01LogP0 q11EdgeS004G035082F01LogP1 q11EdgeS004G035082F01LogP0_exact hBridge19
theorem q11EdgeS004G035082F01LogP2_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F01LogP2 := by
  have hBridge1 : q11EdgeS004G035082F01LogP2 = N3.frac (8880730903716130096771486693670640480066008641) (12815126087221541656675251563352303696473733264961) := rfl
  have hBridge2 : q11EdgeS004G035082F01LogP1 = N3.frac (94237629977181249657121) (3579822074799464339527969) := rfl
  have hBridge3 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt4 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge8 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge10 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge9.trans hBridge8
  have hInt11 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12815126087221541656675251563352303696473733264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94237629977181249657121 : Int) * (94237629977181249657121 : Int) * (12815126087221541656675251563352303696473733264961 : Int) = (8880730903716130096771486693670640480066008641 : Int) * 3579822074799464339527969 * 3579822074799464339527969 := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogP1 * (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (8880730903716130096771486693670640480066008641) (12815126087221541656675251563352303696473733264961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12815126087221541656675251563352303696473733264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12815126087221541656675251563352303696473733264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8880730903716130096771486693670640480066008641 : Int) * 12815126087221541656675251563352303696473733264961 = (8880730903716130096771486693670640480066008641 : Int) * 12815126087221541656675251563352303696473733264961 := rfl
  have hBridge19 : (q11EdgeS004G035082F01LogP1 * (q11EdgeS004G035082F01LogY ^ 2)) = q11EdgeS004G035082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 1 q11EdgeS004G035082F01LogP1 q11EdgeS004G035082F01LogP2 q11EdgeS004G035082F01LogP1_exact hBridge19
theorem q11EdgeS004G035082F01LogP3_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F01LogP3 := by
  have hBridge1 : q11EdgeS004G035082F01LogP3 = N3.frac (836899032831319111737226982407069825981375384393759058158628273182561) (45875871258374160464164810448250701267075808294575660774971898203947194209) := rfl
  have hBridge2 : q11EdgeS004G035082F01LogP2 = N3.frac (8880730903716130096771486693670640480066008641) (12815126087221541656675251563352303696473733264961) := rfl
  have hBridge3 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt4 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge8 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge10 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge9.trans hBridge8
  have hInt11 : (12815126087221541656675251563352303696473733264961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45875871258374160464164810448250701267075808294575660774971898203947194209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8880730903716130096771486693670640480066008641 : Int) * (94237629977181249657121 : Int) * (45875871258374160464164810448250701267075808294575660774971898203947194209 : Int) = (836899032831319111737226982407069825981375384393759058158628273182561 : Int) * 12815126087221541656675251563352303696473733264961 * 3579822074799464339527969 := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogP2 * (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (836899032831319111737226982407069825981375384393759058158628273182561) (45875871258374160464164810448250701267075808294575660774971898203947194209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45875871258374160464164810448250701267075808294575660774971898203947194209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45875871258374160464164810448250701267075808294575660774971898203947194209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (836899032831319111737226982407069825981375384393759058158628273182561 : Int) * 45875871258374160464164810448250701267075808294575660774971898203947194209 = (836899032831319111737226982407069825981375384393759058158628273182561 : Int) * 45875871258374160464164810448250701267075808294575660774971898203947194209 := rfl
  have hBridge19 : (q11EdgeS004G035082F01LogP2 * (q11EdgeS004G035082F01LogY ^ 2)) = q11EdgeS004G035082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 2 q11EdgeS004G035082F01LogP2 q11EdgeS004G035082F01LogP3 q11EdgeS004G035082F01LogP2_exact hBridge19
theorem q11EdgeS004G035082F01LogP4_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F01LogP4 := by
  have hBridge1 : q11EdgeS004G035082F01LogP4 = N3.frac (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881) (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521) := rfl
  have hBridge2 : q11EdgeS004G035082F01LogP3 = N3.frac (836899032831319111737226982407069825981375384393759058158628273182561) (45875871258374160464164810448250701267075808294575660774971898203947194209) := rfl
  have hBridge3 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt4 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge8 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge10 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge9.trans hBridge8
  have hInt11 : (45875871258374160464164810448250701267075808294575660774971898203947194209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (836899032831319111737226982407069825981375384393759058158628273182561 : Int) * (94237629977181249657121 : Int) * (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 : Int) = (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881 : Int) * 45875871258374160464164810448250701267075808294575660774971898203947194209 * 3579822074799464339527969 := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogP3 * (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881) (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881 : Int) * 164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 = (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881 : Int) * 164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 := rfl
  have hBridge19 : (q11EdgeS004G035082F01LogP3 * (q11EdgeS004G035082F01LogY ^ 2)) = q11EdgeS004G035082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 3 q11EdgeS004G035082F01LogP3 q11EdgeS004G035082F01LogP4 q11EdgeS004G035082F01LogP3_exact hBridge19
theorem q11EdgeS004G035082F01LogP5_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F01LogP5 := by
  have hBridge1 : q11EdgeS004G035082F01LogP5 = N3.frac (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601) (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849) := rfl
  have hBridge2 : q11EdgeS004G035082F01LogP4 = N3.frac (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881) (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521) := rfl
  have hBridge3 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt4 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge8 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge10 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge9.trans hBridge8
  have hInt11 : (164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78867381384218712771446687134970241726847265273240636016598192581812194959373132500686666881 : Int) * (94237629977181249657121 : Int) * (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 : Int) = (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601 : Int) * 164227456631386100096681508699249695580033419366635942943770743276601073144638238398042609030331521 * 3579822074799464339527969 := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogP4 * (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601) (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601 : Int) * 587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 = (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601 : Int) * 587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 := rfl
  have hBridge19 : (q11EdgeS004G035082F01LogP4 * (q11EdgeS004G035082F01LogY ^ 2)) = q11EdgeS004G035082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 4 q11EdgeS004G035082F01LogP4 q11EdgeS004G035082F01LogP5 q11EdgeS004G035082F01LogP4_exact hBridge19
theorem q11EdgeS004G035082F01LogP6_exact : (q11EdgeS004G035082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F01LogP6 := by
  have hBridge1 : q11EdgeS004G035082F01LogP6 = N3.frac (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721) (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681) := rfl
  have hBridge2 : q11EdgeS004G035082F01LogP5 = N3.frac (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601) (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849) := rfl
  have hBridge3 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hInt4 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge8 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge10 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge9.trans hBridge8
  have hInt11 : (587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7432275104155235807228757853258108592443222809775542410383431098466336314357871594552305596739987851406237596509601 : Int) * (94237629977181249657121 : Int) * (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 : Int) = (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721 : Int) * 587905074537207637491043260206994693802897115445659249409467114745730412936510827227059982841449573824840132634264721810849 * 3579822074799464339527969 := rfl
  have hBridge15 : (q11EdgeS004G035082F01LogP5 * (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721) (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721 : Int) * 2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 = (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721 : Int) * 2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 := rfl
  have hBridge19 : (q11EdgeS004G035082F01LogP5 * (q11EdgeS004G035082F01LogY ^ 2)) = q11EdgeS004G035082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01LogY ^ 2) 5 q11EdgeS004G035082F01LogP5 q11EdgeS004G035082F01LogP6 q11EdgeS004G035082F01LogP5_exact hBridge19
def q11EdgeS004G035082F01LogPositive : QI := ⟨((336065437823 : Rat) / 137438953472), ((1344261751415 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082F01LogPositive_exact : logPos q11EdgeS004G035082F01LogArgument q11EdgeS004G035082F01LogK = q11EdgeS004G035082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G035082F01LogArgument q11EdgeS004G035082F01LogK q11EdgeS004G035082F01LogDown q11EdgeS004G035082F01LogUp q11EdgeS004G035082F01LogY q11EdgeS004G035082F01LogH0 q11EdgeS004G035082F01LogP6 q11EdgeS004G035082F01LogPositive
    q11EdgeS004G035082F01LogDown_exact q11EdgeS004G035082F01LogUp_exact q11EdgeS004G035082F01LogY_exact q11EdgeS004G035082F01LogH0_exact q11EdgeS004G035082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F01LogDown = N3.frac (792530146287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G035082F01LogUp = N3.frac (49533134143) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G035082F01LogY = N3.frac (-306981481489) (1892041774063) := rfl
  have hBridge7 : q11EdgeS004G035082F01LogH0 = N3.frac (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876) (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255) := rfl
  have hBridge8 : q11EdgeS004G035082F01LogP6 = N3.frac (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721) (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792530146287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792530146286 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G035082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892041774063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892041774062 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306981481489 : Int) * 1 < (0 : Int) * 1892041774063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306981481488 rfl
  have hBridge16 : q11EdgeS004G035082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G035082F01LogY) = N3.frac (306981481489) (1892041774063) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306981481489) (1892041774063))
  have hInt18 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306981481489 : Int) * (293607726920304625938959979968689686250357196981268018021866056838222549663136858855274777873803595494060562686698407372573876 : Int) * (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) = (-90132134986612861505921912334670123719249245684743054754127193324520237497076630822354139953875625228181596433851631249369568441578981364 : Int) * 1892041774063 * 291013011895917780558066413802462373432434072145601328457686221799136554403572859477394691506517539043295865653961037296370255 := rfl
  have hBridge22 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0) = N3.frac (-90132134986612861505921912334670123719249245684743054754127193324520237497076630822354139953875625228181596433851631249369568441578981364) (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90132134986612861505921912334670123719249245684743054754127193324520237497076630822354139953875625228181596433851631249369568441578981364 : Int) * (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) = (-180264269973225723011843824669340247438498491369486109508254386649040474994153261644708279907751250456363192867703262498739136883157962728 : Int) * 1 * 550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) = N3.frac (-180264269973225723011843824669340247438498491369486109508254386649040474994153261644708279907751250456363192867703262498739136883157962728) (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3981982724056297501131347221756704904705659236246404213306009336820392660708680227372112358684005062792532529112809297302653063411246756085543294387466415641903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306981481489 : Int) * (700399991153997344483061665421087615423662497744087142160116485817799044540031607530637578893609103541205409823074691827957201327634518721 : Int) * (3981982724056297501131347221756704904705659236246404213306009336820392660708680227372112358684005062792532529112809297302653063411246756085543294387466415641903 : Int) = (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * 1892041774063 * 2104595563714920377131856729288788911676780734129164648695474291336961664967156080603102754540983823571989773745753428357798297441135389723563135681 := rfl
  have hBridge32 : ((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) = N3.frac (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569) (3981982724056297501131347221756704904705659236246404213306009336820392660708680227372112358684005062792532529112809297302653063411246756085543294387466415641903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892041774063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306981481489 : Int) * (-306981481489 : Int) * (3579822074799464339527969 : Int) = (94237629977181249657121 : Int) * 1892041774063 * 1892041774063 := rfl
  have hBridge37 : (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) = N3.frac (94237629977181249657121) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G035082F01LogY ^ 2) = (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogY) := pow_two q11EdgeS004G035082F01LogY
  have hBridge39 : (q11EdgeS004G035082F01LogY ^ 2) = N3.frac (94237629977181249657121) (3579822074799464339527969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3579822074799464339527969 - (94237629977181249657121 : Int) * 1) * (3579822074799464339527969 : Int) = (3485584444822283089870848 : Int) * 1 * 3579822074799464339527969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2)) = N3.frac (3485584444822283089870848) (3579822074799464339527969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3981982724056297501131347221756704904705659236246404213306009336820392660708680227372112358684005062792532529112809297302653063411246756085543294387466415641903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3579822074799464339527969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3877158348239751753150399877251487003438106166261173774445708679352756770275429712763212808944191643098522717454749112514072005765054765959147480950522014334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3485584444822283089870848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * 3579822074799464339527969 * (3877158348239751753150399877251487003438106166261173774445708679352756770275429712763212808944191643098522717454749112514072005765054765959147480950522014334976 : Int) = (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * 3981982724056297501131347221756704904705659236246404213306009336820392660708680227372112358684005062792532529112809297302653063411246756085543294387466415641903 * (3485584444822283089870848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))) = N3.frac (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569) (3877158348239751753150399877251487003438106166261173774445708679352756770275429712763212808944191643098522717454749112514072005765054765959147480950522014334976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3877158348239751753150399877251487003438106166261173774445708679352756770275429712763212808944191643098522717454749112514072005765054765959147480950522014334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * (1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 : Int) = (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * 1 * 3877158348239751753150399877251487003438106166261173774445708679352756770275429712763212808944191643098522717454749112514072005765054765959147480950522014334976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2)))) = N3.frac (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569) (1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G035082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G035082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G035082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G035082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49533134143 : Int) * 1099511627776 - (792530146287 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G035082F01LogUp - q11EdgeS004G035082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792530146287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792530146287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792530146287 : Int) = (1 : Int) * 1099511627776 * (792530146287 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G035082F01LogUp - q11EdgeS004G035082F01LogDown) / q11EdgeS004G035082F01LogDown) = N3.frac (1) (792530146287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (881172351872670852988727244829883409872296855968448585101297427125626538698961298355275638396407191613300617603352071025925455855694264990715336579664094167040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180264269973225723011843824669340247438498491369486109508254386649040474994153261644708279907751250456363192867703262498739136883157962728 : Int) * 1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 - (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * 550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065) * (881172351872670852988727244829883409872296855968448585101297427125626538698961298355275638396407191613300617603352071025925455855694264990715336579664094167040 : Int) = (-288487757386951270058666515322883901648839710527423999231811884186022551915113903050241487286030650923637269514122891278209301924206017558195864180867794728543 : Int) * 550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 * 1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) = N3.frac (-288487757386951270058666515322883901648839710527423999231811884186022551915113903050241487286030650923637269514122891278209301924206017558195864180867794728543) (881172351872670852988727244829883409872296855968448585101297427125626538698961298355275638396407191613300617603352071025925455855694264990715336579664094167040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G035082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (881172351872670852988727244829883409872296855968448585101297427125626538698961298355275638396407191613300617603352071025925455855694264990715336579664094167040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84035144030825696276543354495037404048185048672528131971482985222399381513496522746589244689598769341783582458815772154419465623444963931151899011579904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-288487757386951270058666515322883901648839710527423999231811884186022551915113903050241487286030650923637269514122891278209301924206017558195864180867794728543 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 881172351872670852988727244829883409872296855968448585101297427125626538698961298355275638396407191613300617603352071025925455855694264990715336579664094167040) * (84035144030825696276543354495037404048185048672528131971482985222399381513496522746589244689598769341783582458815772154419465623444963931151899011579904000000000000000000000 : Int) = (205482556129905711563763623380757326579606543607528153000538093979217432851246787362409280349622564240939364171800516317662728699698277411968839797709103893382943964190764497 : Int) * 881172351872670852988727244829883409872296855968448585101297427125626538698961298355275638396407191613300617603352071025925455855694264990715336579664094167040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogK : Rat) * L2.lo)) = N3.frac (205482556129905711563763623380757326579606543607528153000538093979217432851246787362409280349622564240939364171800516317662728699698277411968839797709103893382943964190764497) (84035144030825696276543354495037404048185048672528131971482985222399381513496522746589244689598769341783582458815772154419465623444963931151899011579904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9692895870599379382875999693128717508595265415652934436114271698381891925688574281908032022360479107746306793636872781285180014412636914897868702376305035837440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180264269973225723011843824669340247438498491369486109508254386649040474994153261644708279907751250456363192867703262498739136883157962728 : Int) * 1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 + (215009826919336599553782150917509119204426199943809991290228710465160408418187599446641332925496240119136432864348862274448423172043482232908085455569 : Int) * 550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065) * (9692895870599379382875999693128717508595265415652934436114271698381891925688574281908032022360479107746306793636872781285180014412636914897868702376305035837440 : Int) = (-3173365329106365701451965673013901408962145623757401992111830813143960966414648849370780365679923830905047563463987475416813698421781961419719683660464887458283 : Int) * 550608775302969200634669507755787178666908160526650870337010206721030030035329107911287655163250042698502377418513750669304086380703696065 * 1938579174119875876575199938625743501719053083130586887222854339676378385137714856381606404472095821549261358727374556257036002882527382979573740475261007167488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) = N3.frac (-3173365329106365701451965673013901408962145623757401992111830813143960966414648849370780365679923830905047563463987475416813698421781961419719683660464887458283) (9692895870599379382875999693128717508595265415652934436114271698381891925688574281908032022360479107746306793636872781285180014412636914897868702376305035837440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9692895870599379382875999693128717508595265415652934436114271698381891925688574281908032022360479107746306793636872781285180014412636914897868702376305035837440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792530146287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3230965290199793127625333231042905836198421805217644812038090566127297308562858093969344007453493035915435597878957593761726671470878971632622900792101678612480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3173365329106365701451965673013901408962145623757401992111830813143960966414648849370780365679923830905047563463987475416813698421781961419719683660464887458283 : Int) * 792530146287 + (1 : Int) * 9692895870599379382875999693128717508595265415652934436114271698381891925688574281908032022360479107746306793636872781285180014412636914897868702376305035837440) * (3230965290199793127625333231042905836198421805217644812038090566127297308562858093969344007453493035915435597878957593761726671470878971632622900792101678612480 : Int) = (-1057788443031378461084654433136917850106759933727212901523568144395637539605630653602680843252045897512910001117881805929558532748021289863855544160917469449721 : Int) * 9692895870599379382875999693128717508595265415652934436114271698381891925688574281908032022360479107746306793636872781285180014412636914897868702376305035837440 * 792530146287 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogUp - q11EdgeS004G035082F01LogDown) / q11EdgeS004G035082F01LogDown)) = N3.frac (-1057788443031378461084654433136917850106759933727212901523568144395637539605630653602680843252045897512910001117881805929558532748021289863855544160917469449721) (3230965290199793127625333231042905836198421805217644812038090566127297308562858093969344007453493035915435597878957593761726671470878971632622900792101678612480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G035082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3230965290199793127625333231042905836198421805217644812038090566127297308562858093969344007453493035915435597878957593761726671470878971632622900792101678612480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (308128861446360886347325633148470481510011845132603150562104279148797732216153916737493897195195487586539802348991164566204707285964867747556963042459648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1057788443031378461084654433136917850106759933727212901523568144395637539605630653602680843252045897512910001117881805929558532748021289863855544160917469449721 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3230965290199793127625333231042905836198421805217644812038090566127297308562858093969344007453493035915435597878957593761726671470878971632622900792101678612480) * (308128861446360886347325633148470481510011845132603150562104279148797732216153916737493897195195487586539802348991164566204707285964867747556963042459648000000000000000000000 : Int) = (753436039211726183649237649254305403317056885753356889683079812433899436493905471265283123296114446516504539147384551509750951928723021112515728986547222995003763781578943831 : Int) * 3230965290199793127625333231042905836198421805217644812038090566127297308562858093969344007453493035915435597878957593761726671470878971632622900792101678612480 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogUp - q11EdgeS004G035082F01LogDown) / q11EdgeS004G035082F01LogDown)) + ((q11EdgeS004G035082F01LogK : Rat) * L2.hi)) = N3.frac (753436039211726183649237649254305403317056885753356889683079812433899436493905471265283123296114446516504539147384551509750951928723021112515728986547222995003763781578943831) (308128861446360886347325633148470481510011845132603150562104279148797732216153916737493897195195487586539802348991164566204707285964867747556963042459648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84035144030825696276543354495037404048185048672528131971482985222399381513496522746589244689598769341783582458815772154419465623444963931151899011579904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2688523502584 : Int) * 84035144030825696276543354495037404048185048672528131971482985222399381513496522746589244689598769341783582458815772154419465623444963931151899011579904000000000000000000000 ≤ (205482556129905711563763623380757326579606543607528153000538093979217432851246787362409280349622564240939364171800516317662728699698277411968839797709103893382943964190764497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59494815870381452945578205463933442288553807122389680100327309729361640568429497919130771386456825968077131808278899277289220761022230613456299881307937382381726682339868672 rfl
  have hInt115 : (205482556129905711563763623380757326579606543607528153000538093979217432851246787362409280349622564240939364171800516317662728699698277411968839797709103893382943964190764497 : Int) * 1099511627776 < ((2688523502584 : Int)+1) * 84035144030825696276543354495037404048185048672528131971482985222399381513496522746589244689598769341783582458815772154419465623444963931151899011579904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24540328160444243330965149031103961759631241550138451871155675493037740945067024827458473303141943373706450650536872877130244862422733317695599130271966617618273317660131327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogK : Rat) * L2.lo))) = N3.frac (2688523502584) 1099511627776 := root129_rdn_cert (2688523502584 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (308128861446360886347325633148470481510011845132603150562104279148797732216153916737493897195195487586539802348991164566204707285964867747556963042459648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2688523502830 : Int)-1) * 308128861446360886347325633148470481510011845132603150562104279148797732216153916737493897195195487586539802348991164566204707285964867747556963042459648000000000000000000000 < (753436039211726183649237649254305403317056885753356889683079812433899436493905471265283123296114446516504539147384551509750951928723021112515728986547222995003763781578943831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305438633604529204438991804364083171075001491317668451825828300717473809068737046574710909772622004694455329617321584784891646773010038278894064282702038730457855069683449855 rfl
  have hInt119 : (753436039211726183649237649254305403317056885753356889683079812433899436493905471265283123296114446516504539147384551509750951928723021112515728986547222995003763781578943831 : Int) * 1099511627776 ≤ (2688523502830 : Int) * 308128861446360886347325633148470481510011845132603150562104279148797732216153916737493897195195487586539802348991164566204707285964867747556963042459648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2690227841831681908333828784387310435010353814934698736275978431323923147416870162782987422573482892084472731669579781313060512954829468662898759757609269542144930316550144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogUp - q11EdgeS004G035082F01LogDown) / q11EdgeS004G035082F01LogDown)) + ((q11EdgeS004G035082F01LogK : Rat) * L2.hi))) = N3.frac (2688523502830) 1099511627776 := root129_rup_cert (2688523502830 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G035082F01LogPositive.lo = N3.frac (336065437823) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G035082F01LogPositive.hi = N3.frac (1344261751415) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2688523502584 : Int) * 137438953472 = (336065437823 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogK : Rat) * L2.lo))) = q11EdgeS004G035082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2688523502830 : Int) * 549755813888 = (1344261751415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G035082F01LogY * q11EdgeS004G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G035082F01LogY) * q11EdgeS004G035082F01LogP6) / ((1 : Rat) - (q11EdgeS004G035082F01LogY ^ 2))))) + ((q11EdgeS004G035082F01LogUp - q11EdgeS004G035082F01LogDown) / q11EdgeS004G035082F01LogDown)) + ((q11EdgeS004G035082F01LogK : Rat) * L2.hi))) = q11EdgeS004G035082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G035082F01LogValue : QI := ⟨((336065437823 : Rat) / 137438953472), ((1344261751415 : Rat) / 549755813888)⟩
theorem q11EdgeS004G035082F01LogValue_exact : logI q11EdgeS004G035082F01LogArgument = q11EdgeS004G035082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G035082F01LogArgument q11EdgeS004G035082F01LogK q11EdgeS004G035082F01LogPositive q11EdgeS004G035082F01LogValue q11EdgeS004G035082F01LogK_exact q11EdgeS004G035082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F01LogArgument = N3.frac (12816572266342359657946424423092033241) (1111311845761858516815968106025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1111311845761858516815968106025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111311845761858516815968106024999999 rfl
  have hInt7 : (0 : Int) * 1111311845761858516815968106025000000 < (12816572266342359657946424423092033241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12816572266342359657946424423092033240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G035082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F01LogPositive.lo = N3.frac (336065437823) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G035082F01LogPositive.hi = N3.frac (1344261751415) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G035082F01LogValue.lo = N3.frac (336065437823) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G035082F01LogValue.hi = N3.frac (1344261751415) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (336065437823 : Int) * 137438953472 = (336065437823 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G035082F01LogPositive.lo = q11EdgeS004G035082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1344261751415 : Int) * 549755813888 = (1344261751415 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G035082F01LogPositive.hi = q11EdgeS004G035082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G035082F01AtanMagnitude : Rat := ((3420286396404537829 : Rat) / 1057456019375000000)
def q11EdgeS004G035082F01AtanReduced : Rat := ((1057456019375000000 : Rat) / 3420286396404537829)
def q11EdgeS004G035082F01AtanRatio : Rat := ((809537681095462171 : Rat) / 14738601604993151316)
def q11EdgeS004G035082F01AtanDown : Rat := ((7549020909 : Rat) / 137438953472)
def q11EdgeS004G035082F01AtanUp : Rat := ((60392167273 : Rat) / 1099511627776)
def q11EdgeS004G035082F01AtanIndex : Nat := 1
theorem q11EdgeS004G035082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G035082F01AtanArgument = q11EdgeS004G035082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G035082F01AtanArgument = N3.frac (3420286396404537829) (1057456019375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (0 : Int) * 1057456019375000000 ≤ (3420286396404537829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3420286396404537829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G035082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G035082F01AtanMagnitude = N3.frac (3420286396404537829) (1057456019375000000) := rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3420286396404537829 : Int) * 1057456019375000000 = (3420286396404537829 : Int) * 1057456019375000000 := rfl
  have hBridge11 : q11EdgeS004G035082F01AtanArgument = q11EdgeS004G035082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G035082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G035082F01AtanMagnitude = q11EdgeS004G035082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G035082F01AtanMagnitude = N3.frac (3420286396404537829) (1057456019375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt5 : (1 : Int) * 1057456019375000000 < (3420286396404537829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362830377029537828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1057456019375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1057456019375000000 * (3420286396404537829 : Int) = (1057456019375000000 : Int) * 1 * (3420286396404537829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G035082F01AtanMagnitude) = N3.frac (1057456019375000000) (3420286396404537829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G035082F01AtanReduced = N3.frac (1057456019375000000) (3420286396404537829) := rfl
  have hInt14 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1057456019375000000 : Int) * 3420286396404537829 = (1057456019375000000 : Int) * 3420286396404537829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G035082F01AtanMagnitude) = q11EdgeS004G035082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G035082F01AtanIndex_exact : atIdx q11EdgeS004G035082F01AtanReduced = q11EdgeS004G035082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G035082F01AtanReduced = N3.frac (1057456019375000000) (3420286396404537829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3420286396404537829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420286396404537828 rfl
  have hInt12 : (1 : Int) * 3420286396404537829 ≤ (1057456019375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5039361758595462171 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G035082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3420286396404537829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420286396404537828 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1057456019375000000 : Int) * 8 < (3 : Int) * 3420286396404537829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801211034213613486 rfl
  have hBridge25 : q11EdgeS004G035082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G035082F01AtanIndex]
theorem q11EdgeS004G035082F01AtanRatio_exact : (q11EdgeS004G035082F01AtanReduced - (q11EdgeS004G035082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G035082F01AtanReduced * ((q11EdgeS004G035082F01AtanIndex : Rat) / 4)) = q11EdgeS004G035082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G035082F01AtanReduced = N3.frac (1057456019375000000) (3420286396404537829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G035082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G035082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G035082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13681145585618151316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1057456019375000000 : Int) * 4 - (1 : Int) * 3420286396404537829) * (13681145585618151316 : Int) = (809537681095462171 : Int) * 3420286396404537829 * 4 := rfl
  have hBridge16 : (q11EdgeS004G035082F01AtanReduced - ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (809537681095462171) (13681145585618151316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1057456019375000000 : Int) * (1 : Int) * (3420286396404537829 : Int) = (264364004843750000 : Int) * 3420286396404537829 * 4 := rfl
  have hBridge22 : (q11EdgeS004G035082F01AtanReduced * ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (264364004843750000) (3420286396404537829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3420286396404537829 + (264364004843750000 : Int) * 1) * (3420286396404537829 : Int) = (3684650401248287829 : Int) * 1 * 3420286396404537829 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G035082F01AtanReduced * ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3684650401248287829) (3420286396404537829) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13681145585618151316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3420286396404537829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14738601604993151316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3684650401248287829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (809537681095462171 : Int) * 3420286396404537829 * (14738601604993151316 : Int) = (809537681095462171 : Int) * 13681145585618151316 * (3684650401248287829 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082F01AtanReduced - ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F01AtanReduced * ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (809537681095462171) (14738601604993151316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G035082F01AtanRatio = N3.frac (809537681095462171) (14738601604993151316) := rfl
  have hInt35 : (14738601604993151316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14738601604993151316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (809537681095462171 : Int) * 14738601604993151316 = (809537681095462171 : Int) * 14738601604993151316 := rfl
  have hBridge38 : ((q11EdgeS004G035082F01AtanReduced - ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G035082F01AtanReduced * ((q11EdgeS004G035082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G035082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G035082F01AtanDown_exact : rdn q11EdgeS004G035082F01AtanRatio = q11EdgeS004G035082F01AtanDown := by
  have hBridge1 : q11EdgeS004G035082F01AtanRatio = N3.frac (809537681095462171) (14738601604993151316) := rfl
  have hInt2 : 0 < (14738601604993151316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60392167272 : Int) * 14738601604993151316 ≤ (809537681095462171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3165929792961931744 rfl
  have hInt4 : (809537681095462171 : Int) * 1099511627776 < ((60392167272 : Int)+1) * 14738601604993151316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11572671812031219571 rfl
  have hBridge5 : (rdn q11EdgeS004G035082F01AtanRatio) = N3.frac (60392167272) 1099511627776 := root129_rdn_cert (60392167272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60392167272 : Int) * 137438953472 = (7549020909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G035082F01AtanRatio) = q11EdgeS004G035082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G035082F01AtanUp_exact : rup q11EdgeS004G035082F01AtanRatio = q11EdgeS004G035082F01AtanUp := by
  have hBridge1 : q11EdgeS004G035082F01AtanRatio = N3.frac (809537681095462171) (14738601604993151316) := rfl
  have hInt2 : 0 < (14738601604993151316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60392167273 : Int)-1) * 14738601604993151316 < (809537681095462171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3165929792961931743 rfl
  have hInt4 : (809537681095462171 : Int) * 1099511627776 ≤ (60392167273 : Int) * 14738601604993151316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11572671812031219572 rfl
  have hBridge5 : (rup q11EdgeS004G035082F01AtanRatio) = N3.frac (60392167273) 1099511627776 := root129_rup_cert (60392167273 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G035082F01AtanUp = N3.frac (60392167273) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60392167273 : Int) * 1099511627776 = (60392167273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G035082F01AtanRatio) = q11EdgeS004G035082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G035082F01AtanH0 : Rat := ((924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G035082F01AtanH1 : Rat := ((48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G035082F01AtanH2 : Rat := ((517863226762798600086184597901294698879588599164497434021911322532853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G035082F01AtanH3 : Rat := ((3915744110359524149435446257167386741573562231 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G035082F01AtanH4 : Rat := ((207271235796103716726095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G035082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G035082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G035082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G035082F01AtanP1 : Rat := ((56987716684519186281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G035082F01AtanP2 : Rat := ((3247599852915026437231964778802378610961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G035082F01AtanP3 : Rat := ((185073300322607707421156217588019824834576319558302787426041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G035082F01AtanP4 : Rat := ((10546904804653701349098505591449057807577693269174142389284844898643703789343521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G035082F01AtanP5 : Rat := ((601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G035082F01AtanP6 : Rat := ((34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G035082F01AtanH6_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 6 0 = q11EdgeS004G035082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G035082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G035082F01AtanH5_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 5 1 = q11EdgeS004G035082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-56987716684519186281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH6)) = q11EdgeS004G035082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F01AtanDown ^ 2) 5 0 q11EdgeS004G035082F01AtanH6 q11EdgeS004G035082F01AtanH5 q11EdgeS004G035082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_34e931870dc93791 : q11EdgeS004G035082F01AtanH4 = N3.frac (207271235796103716726095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanH4_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 4 2 = q11EdgeS004G035082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH4 = N3.frac (207271235796103716726095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_34e931870dc93791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-56987716684519186281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-56987716684519186281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH5) = N3.frac (-56987716684519186281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-56987716684519186281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207271235796103716726095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH5)) = N3.frac (207271235796103716726095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207271235796103716726095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207271235796103716726095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH5)) = q11EdgeS004G035082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F01AtanDown ^ 2) 4 1 q11EdgeS004G035082F01AtanH5 q11EdgeS004G035082F01AtanH4 q11EdgeS004G035082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a72779c7fd039b72 : q11EdgeS004G035082F01AtanH3 = N3.frac (3915744110359524149435446257167386741573562231) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanH3_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 3 3 = q11EdgeS004G035082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH3 = N3.frac (3915744110359524149435446257167386741573562231) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a72779c7fd039b72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F01AtanH4 = N3.frac (207271235796103716726095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_34e931870dc93791
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-56987716684519186281 : Int) * (207271235796103716726095 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1312434940266503353548594116960697639855855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH4) = N3.frac (-1312434940266503353548594116960697639855855) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1312434940266503353548594116960697639855855 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3915744110359524149435446257167386741573562231 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH4)) = N3.frac (3915744110359524149435446257167386741573562231) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3915744110359524149435446257167386741573562231 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3915744110359524149435446257167386741573562231 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH4)) = q11EdgeS004G035082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F01AtanDown ^ 2) 3 2 q11EdgeS004G035082F01AtanH4 q11EdgeS004G035082F01AtanH3 q11EdgeS004G035082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39b45ccc5172e779 : q11EdgeS004G035082F01AtanH2 = N3.frac (517863226762798600086184597901294698879588599164497434021911322532853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanH2_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 2 4 = q11EdgeS004G035082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH2 = N3.frac (517863226762798600086184597901294698879588599164497434021911322532853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_39b45ccc5172e779
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F01AtanH3 = N3.frac (3915744110359524149435446257167386741573562231) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a72779c7fd039b72
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-56987716684519186281 : Int) * (3915744110359524149435446257167386741573562231 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-223149315970243192231088504766638317585286193881717247866634952911 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH3) = N3.frac (-223149315970243192231088504766638317585286193881717247866634952911) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-223149315970243192231088504766638317585286193881717247866634952911 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517863226762798600086184597901294698879588599164497434021911322532853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH3)) = N3.frac (517863226762798600086184597901294698879588599164497434021911322532853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517863226762798600086184597901294698879588599164497434021911322532853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517863226762798600086184597901294698879588599164497434021911322532853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH3)) = q11EdgeS004G035082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F01AtanDown ^ 2) 2 3 q11EdgeS004G035082F01AtanH3 q11EdgeS004G035082F01AtanH2 q11EdgeS004G035082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e124a97d80d84ed : q11EdgeS004G035082F01AtanH1 = N3.frac (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanH1_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 1 5 = q11EdgeS004G035082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH1 = N3.frac (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6e124a97d80d84ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F01AtanH2 = N3.frac (517863226762798600086184597901294698879588599164497434021911322532853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_39b45ccc5172e779
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-56987716684519186281 : Int) * (517863226762798600086184597901294698879588599164497434021911322532853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-29511842848089280575432942922054195757404940919459127352895880226677851058277075449389693 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH2) = N3.frac (-29511842848089280575432942922054195757404940919459127352895880226677851058277075449389693) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-29511842848089280575432942922054195757404940919459127352895880226677851058277075449389693 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH2)) = N3.frac (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH2)) = q11EdgeS004G035082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F01AtanDown ^ 2) 1 4 q11EdgeS004G035082F01AtanH2 q11EdgeS004G035082F01AtanH1 q11EdgeS004G035082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea13cf01fcbc7318 : q11EdgeS004G035082F01AtanH0 = N3.frac (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanH0_exact : hsum (-q11EdgeS004G035082F01AtanDown ^ 2) 0 6 = q11EdgeS004G035082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge8 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (-56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G035082F01AtanH0 = N3.frac (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ea13cf01fcbc7318
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G035082F01AtanH1 = N3.frac (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6e124a97d80d84ed
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-56987716684519186281 : Int) * (48927642652004303609108175548584499413028743399828213648873441921909766472380458266189830281 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-929424879164606073217055493885892493724470349427480749974560556766984755363908496934695201186656971409204524987 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH1) = N3.frac (-929424879164606073217055493885892493724470349427480749974560556766984755363908496934695201186656971409204524987) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-929424879164606073217055493885892493724470349427480749974560556766984755363908496934695201186656971409204524987 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH1)) = N3.frac (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G035082F01AtanDown ^ 2)) * q11EdgeS004G035082F01AtanH1)) = q11EdgeS004G035082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G035082F01AtanDown ^ 2) 0 5 q11EdgeS004G035082F01AtanH1 q11EdgeS004G035082F01AtanH0 q11EdgeS004G035082F01AtanH1_exact hBridge33
theorem q11EdgeS004G035082F01AtanP0_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G035082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G035082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f1b67787088f87c : q11EdgeS004G035082F01AtanP1 = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanP1_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G035082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP1 = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f1b67787088f87c
  have hBridge2 : q11EdgeS004G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge10 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (56987716684519186281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01AtanP0 * (q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56987716684519186281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (56987716684519186281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F01AtanP0 * (q11EdgeS004G035082F01AtanDown ^ 2)) = q11EdgeS004G035082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01AtanDown ^ 2) 0 q11EdgeS004G035082F01AtanP0 q11EdgeS004G035082F01AtanP1 q11EdgeS004G035082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aec48dab4064f145 : q11EdgeS004G035082F01AtanP2 = N3.frac (3247599852915026437231964778802378610961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanP2_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G035082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP2 = N3.frac (3247599852915026437231964778802378610961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aec48dab4064f145
  have hBridge2 : q11EdgeS004G035082F01AtanP1 = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f1b67787088f87c
  have hBridge3 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge10 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56987716684519186281 : Int) * (56987716684519186281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3247599852915026437231964778802378610961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01AtanP1 * (q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (3247599852915026437231964778802378610961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3247599852915026437231964778802378610961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3247599852915026437231964778802378610961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F01AtanP1 * (q11EdgeS004G035082F01AtanDown ^ 2)) = q11EdgeS004G035082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01AtanDown ^ 2) 1 q11EdgeS004G035082F01AtanP1 q11EdgeS004G035082F01AtanP2 q11EdgeS004G035082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_467a9b53bc2fa295 : q11EdgeS004G035082F01AtanP3 = N3.frac (185073300322607707421156217588019824834576319558302787426041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanP3_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G035082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP3 = N3.frac (185073300322607707421156217588019824834576319558302787426041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_467a9b53bc2fa295
  have hBridge2 : q11EdgeS004G035082F01AtanP2 = N3.frac (3247599852915026437231964778802378610961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aec48dab4064f145
  have hBridge3 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge10 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3247599852915026437231964778802378610961 : Int) * (56987716684519186281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (185073300322607707421156217588019824834576319558302787426041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01AtanP2 * (q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (185073300322607707421156217588019824834576319558302787426041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185073300322607707421156217588019824834576319558302787426041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (185073300322607707421156217588019824834576319558302787426041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F01AtanP2 * (q11EdgeS004G035082F01AtanDown ^ 2)) = q11EdgeS004G035082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01AtanDown ^ 2) 2 q11EdgeS004G035082F01AtanP2 q11EdgeS004G035082F01AtanP3 q11EdgeS004G035082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4da55063a17b3755 : q11EdgeS004G035082F01AtanP4 = N3.frac (10546904804653701349098505591449057807577693269174142389284844898643703789343521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanP4_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G035082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP4 = N3.frac (10546904804653701349098505591449057807577693269174142389284844898643703789343521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4da55063a17b3755
  have hBridge2 : q11EdgeS004G035082F01AtanP3 = N3.frac (185073300322607707421156217588019824834576319558302787426041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_467a9b53bc2fa295
  have hBridge3 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge10 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185073300322607707421156217588019824834576319558302787426041 : Int) * (56987716684519186281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (10546904804653701349098505591449057807577693269174142389284844898643703789343521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01AtanP3 * (q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (10546904804653701349098505591449057807577693269174142389284844898643703789343521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10546904804653701349098505591449057807577693269174142389284844898643703789343521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (10546904804653701349098505591449057807577693269174142389284844898643703789343521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F01AtanP3 * (q11EdgeS004G035082F01AtanDown ^ 2)) = q11EdgeS004G035082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01AtanDown ^ 2) 3 q11EdgeS004G035082F01AtanP3 q11EdgeS004G035082F01AtanP4 q11EdgeS004G035082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c30fb1a620ef6424 : q11EdgeS004G035082F01AtanP5 = N3.frac (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanP5_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G035082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP5 = N3.frac (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c30fb1a620ef6424
  have hBridge2 : q11EdgeS004G035082F01AtanP4 = N3.frac (10546904804653701349098505591449057807577693269174142389284844898643703789343521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4da55063a17b3755
  have hBridge3 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge10 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10546904804653701349098505591449057807577693269174142389284844898643703789343521 : Int) * (56987716684519186281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01AtanP4 * (q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F01AtanP4 * (q11EdgeS004G035082F01AtanDown ^ 2)) = q11EdgeS004G035082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01AtanDown ^ 2) 4 q11EdgeS004G035082F01AtanP4 q11EdgeS004G035082F01AtanP5 q11EdgeS004G035082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0fb56c3a7bac4309 : q11EdgeS004G035082F01AtanP6 = N3.frac (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanP6_exact : (q11EdgeS004G035082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G035082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G035082F01AtanP6 = N3.frac (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0fb56c3a7bac4309
  have hBridge2 : q11EdgeS004G035082F01AtanP5 = N3.frac (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c30fb1a620ef6424
  have hBridge3 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7549020909 : Int) * (7549020909 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (56987716684519186281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G035082F01AtanDown ^ 2) = (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanDown) := pow_two q11EdgeS004G035082F01AtanDown
  have hBridge10 : (q11EdgeS004G035082F01AtanDown ^ 2) = N3.frac (56987716684519186281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (601044022906199305495963402149611895177657914066020053326220833387247340280114439613459234099435401 : Int) * (56987716684519186281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G035082F01AtanP5 * (q11EdgeS004G035082F01AtanDown ^ 2)) = N3.frac (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G035082F01AtanP5 * (q11EdgeS004G035082F01AtanDown ^ 2)) = q11EdgeS004G035082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G035082F01AtanDown ^ 2) 5 q11EdgeS004G035082F01AtanP5 q11EdgeS004G035082F01AtanP6 q11EdgeS004G035082F01AtanP5_exact hBridge19
def q11EdgeS004G035082F01AtanSeries : QI := ⟨((1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419 : Rat) / (5005 * 2 ^ 481)), ((1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G035082F01AtanShifted : QI := ⟨((893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747 : Rat) / (477313995361328125 * 2 ^ 481)), ((893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G035082F01AtanPositive : QI := ⟨((3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531 : Rat) / (477313995361328125 * 2 ^ 481)), ((3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G035082F01AtanValue : QI := ⟨((1397420393011 : Rat) / 1099511627776), ((1397420393013 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cf17770280b2abf6 : q11EdgeS004G035082F01AtanSeries.lo = N3.frac (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a98d6a0ca7189099 : q11EdgeS004G035082F01AtanSeries.hi = N3.frac (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanSeries_exact : atser q11EdgeS004G035082F01AtanRatio = q11EdgeS004G035082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G035082F01AtanRatio q11EdgeS004G035082F01AtanDown q11EdgeS004G035082F01AtanUp q11EdgeS004G035082F01AtanH0 q11EdgeS004G035082F01AtanP6 q11EdgeS004G035082F01AtanSeries
    q11EdgeS004G035082F01AtanDown_exact q11EdgeS004G035082F01AtanUp_exact q11EdgeS004G035082F01AtanH0_exact q11EdgeS004G035082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F01AtanDown = N3.frac (7549020909) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G035082F01AtanUp = N3.frac (60392167273) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G035082F01AtanH0 = N3.frac (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ea13cf01fcbc7318
  have hBridge7 : q11EdgeS004G035082F01AtanP6 = N3.frac (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_0fb56c3a7bac4309
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7549020909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7549020909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G035082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7549020909 : Int) * (924960002953591405689931774984342337178864617732188545077667832060091101305819324254193997922024556511900840413253 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (6982542402285363278195996540140283450977177072140583489121603493178328268202467282171161321255665928719791551614319097706977 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanH0) = N3.frac (6982542402285363278195996540140283450977177072140583489121603493178328268202467282171161321255665928719791551614319097706977) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7549020909 : Int) * (34252126492302146139811474896600071362214839458915419317111399221448681760786748463216415420199567493845124534044933681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) = N3.frac (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) / (13 : Rat)) = N3.frac (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6982542402285363278195996540140283450977177072140583489121603493178328268202467282171161321255665928719791551614319097706977 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanH0) - ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) / (13 : Rat))) = N3.frac (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6982542402285363278195996540140283450977177072140583489121603493178328268202467282171161321255665928719791551614319097706977 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (258570019068101728755010461312562551724251935625430746887376454204962419882666100438944337399116555963793573915214086703387336029 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1714654458699961804383066415817647484759613604328512055542287283122035991272734501809844089765809169320846039704006278205876259125302640475392534749 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanH0) + ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) / (13 : Rat))) = N3.frac (1714654458699961804383066415817647484759613604328512055542287283122035991272734501809844089765809169320846039704006278205876259125302640475392534749) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60392167273 : Int) * 137438953472 - (7549020909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G035082F01AtanUp - q11EdgeS004G035082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1714654458699961804383066415817647484759613604328512055542287283122035991272734501809844089765809169320846039704006278205876259125302640475392534749 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanH0) + ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F01AtanUp - q11EdgeS004G035082F01AtanDown)) = N3.frac (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G035082F01AtanSeries.lo = N3.frac (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf17770280b2abf6
  have hBridge52 : q11EdgeS004G035082F01AtanSeries.hi = N3.frac (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a98d6a0ca7189099
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanH0) - ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) / (13 : Rat))) = q11EdgeS004G035082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanH0) + ((q11EdgeS004G035082F01AtanDown * q11EdgeS004G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G035082F01AtanUp - q11EdgeS004G035082F01AtanDown)) = q11EdgeS004G035082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0579e926ee685889 : q11EdgeS004G035082F01AtanShifted.lo = N3.frac (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f954782d4c38b01 : q11EdgeS004G035082F01AtanShifted.hi = N3.frac (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanShifted_exact : atanS q11EdgeS004G035082F01AtanReduced = q11EdgeS004G035082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G035082F01AtanReduced q11EdgeS004G035082F01AtanRatio q11EdgeS004G035082F01AtanIndex q11EdgeS004G035082F01AtanSeries q11EdgeS004G035082F01AtanShifted
    q11EdgeS004G035082F01AtanIndex_exact q11EdgeS004G035082F01AtanRatio_exact q11EdgeS004G035082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G035082F01AtanSeries.lo = N3.frac (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf17770280b2abf6
  have hBridge9 : q11EdgeS004G035082F01AtanSeries.hi = N3.frac (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a98d6a0ca7189099
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1714654458699961605284151733379316343401558393655347227868296851540360887992864763988780780112911831333706242384258186084824344410455878867143792419 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G035082F01AtanSeries.lo) = N3.frac (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1714654458728382334188531357123892528966484406628824360309787493213511447889133717723965625752118436577270935373003281492121276473406864546886412509 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G035082F01AtanSeries.hi) = N3.frac (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G035082F01AtanShifted.lo = N3.frac (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0579e926ee685889
  have hBridge21 : q11EdgeS004G035082F01AtanShifted.hi = N3.frac (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f954782d4c38b01
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G035082F01AtanSeries.lo) = q11EdgeS004G035082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G035082F01AtanSeries.hi) = q11EdgeS004G035082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G035082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ac3ee913bb5e0f44 : q11EdgeS004G035082F01AtanPositive.lo = N3.frac (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1da4ee24adf2d154 : q11EdgeS004G035082F01AtanPositive.hi = N3.frac (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G035082F01AtanPositive_exact : atanP q11EdgeS004G035082F01AtanMagnitude = q11EdgeS004G035082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G035082F01AtanMagnitude q11EdgeS004G035082F01AtanReduced q11EdgeS004G035082F01AtanShifted q11EdgeS004G035082F01AtanPositive
    q11EdgeS004G035082F01AtanReduced_exact q11EdgeS004G035082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F01AtanMagnitude = N3.frac (3420286396404537829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (1 : Int) * 1057456019375000000 < (3420286396404537829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362830377029537828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G035082F01AtanShifted.lo = N3.frac (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0579e926ee685889
  have hBridge24 : q11EdgeS004G035082F01AtanShifted.hi = N3.frac (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5f954782d4c38b01
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (893585199483824601320833685015128276712938858475495302986308800153699896029551157523798359850542318771275637164005856915444169498871573449282509238544643100495949 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F01AtanShifted.hi) = N3.frac (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (893585199481114189393908309103234207991436021340758638988412836819682783074794489808069143479923659469672966382672295526482695344971279501098544646269085442125747 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F01AtanShifted.lo) = N3.frac (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G035082F01AtanPositive.lo = N3.frac (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac3ee913bb5e0f44
  have hBridge46 : q11EdgeS004G035082F01AtanPositive.hi = N3.frac (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1da4ee24adf2d154
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G035082F01AtanShifted.hi) = q11EdgeS004G035082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G035082F01AtanShifted.lo) = q11EdgeS004G035082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G035082F01AtanValue_exact : atanI q11EdgeS004G035082F01AtanArgument = q11EdgeS004G035082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G035082F01AtanArgument q11EdgeS004G035082F01AtanMagnitude q11EdgeS004G035082F01AtanPositive q11EdgeS004G035082F01AtanValue
    q11EdgeS004G035082F01AtanMagnitude_exact q11EdgeS004G035082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F01AtanArgument = N3.frac (3420286396404537829) (1057456019375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1057456019375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057456019374999999 rfl
  have hInt7 : (0 : Int) * 1057456019375000000 ≤ (3420286396404537829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3420286396404537829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G035082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G035082F01AtanPositive.lo = N3.frac (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac3ee913bb5e0f44
  have hBridge10 : q11EdgeS004G035082F01AtanPositive.hi = N3.frac (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1da4ee24adf2d154
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1397420393011 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2465336609553730064863251993316062529877453950406637158554614670075456618014376149317102643320500646008382486463479701425365034611609796622828326325380391481901056 rfl
  have hInt13 : (3787558358226506131917311853414664110200350195170606629818161342483830174520670731781976951780229744051529839912210104931180118013363485316368895892871991533252531 : Int) * 1099511627776 < ((1397420393011 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 514771936575790564650468354110313309407773577981992871133282169624285804622214222520919978946798494093037685324285829655208451387466639984147673674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS004G035082F01AtanPositive.lo) = N3.frac (1397420393011) 1099511627776 := root129_rdn_cert (1397420393011 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1397420393013 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2465357509524734259637069564564892794230889444296867053797024959664148254809913758984305157107884194371210460012155949510694242186298436982055275450053384300658687 rfl
  have hInt17 : (3787558358229216543859137772057205782069421634042475173012483443459790437623866883696204880264031355212322623804880162020648693026202606919955727915142931374657613 : Int) * 1099511627776 ≤ (1397420393013 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 514751036604786369876650782861483045054338084091762975890871880035594167826676612853717465159414945730209711775609581569879243812777999624920724549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS004G035082F01AtanPositive.hi) = N3.frac (1397420393013) 1099511627776 := root129_rup_cert (1397420393013 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G035082F01AtanValue.lo = N3.frac (1397420393011) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G035082F01AtanValue.hi = N3.frac (1397420393013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1397420393011 : Int) * 1099511627776 = (1397420393011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G035082F01AtanPositive.lo) = q11EdgeS004G035082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1397420393013 : Int) * 1099511627776 = (1397420393013 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G035082F01AtanPositive.hi) = q11EdgeS004G035082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G035082F01 : EV := ⟨⟨((274479817431 : Rat) / 137438953472), ((2195838539851 : Rat) / 1099511627776)⟩, ⟨((336065437823 : Rat) / 274877906944), ((1344261751415 : Rat) / 1099511627776)⟩, ⟨((1397420393011 : Rat) / 1099511627776), ((1397420393013 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G035082F01AtU_exact : edge q11EdgeS004G035082F01U q11EdgeS004G035082Y = q11EdgeS004G035082F01 := by
  refine q11Edge082_exact q11EdgeS004G035082F01U q11EdgeS004G035082Y q11EdgeS004G035082F01LogArgument q11EdgeS004G035082F01AtanArgument q11EdgeS004G035082F01LogValue q11EdgeS004G035082F01AtanValue q11EdgeS004G035082F01
    q11EdgeS004G035082F01LogArgument_exact q11EdgeS004G035082F01AtanArgument_exact q11EdgeS004G035082F01LogValue_exact q11EdgeS004G035082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G035082F01U = N3.frac (3420286396404537829) (1054187765894605000) := rfl
  have hBridge5 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := rfl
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
  have hInt17 : 0 < (1054187765894605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054187765894604999 rfl
  have hInt18 : (0 : Int) * 1054187765894605000 ≤ (3420286396404537829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3420286396404537829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G035082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (210837553178921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210837553178920 rfl
  have hInt22 : (0 : Int) * 210837553178921 ≤ (211491203875000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211491203875000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G035082F01LogValue.lo = N3.frac (336065437823) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G035082F01LogValue.hi = N3.frac (1344261751415) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (336065437823 : Int) * (274877906944 : Int) = (336065437823 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) = N3.frac (336065437823) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1344261751415 : Int) * (1099511627776 : Int) = (1344261751415 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) = N3.frac (1344261751415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G035082F01AtanValue.lo = N3.frac (1397420393011) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G035082F01AtanValue.hi = N3.frac (1397420393013) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((336065437823 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (61187530879 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) - (1 : Rat)) = N3.frac (61187530879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3420286396404537829 : Int) * (61187530879 : Int) * (289772926615080490101637120000 : Int) = (209278879495026292987661121691 : Int) * 1054187765894605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) - (1 : Rat))) = N3.frac (209278879495026292987661121691) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (211491203875000 : Int) * (1397420393011 : Int) * (28977292661508049010163712 : Int) = (36942765154671503264703125 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.lo) = N3.frac (36942765154671503264703125) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (289772926615080490101637120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((209278879495026292987661121691 : Int) * 28977292661508049010163712 + (36942765154671503264703125 : Int) * 289772926615080490101637120000) * (289772926615080490101637120000 : Int) = (578706531041741325634692371691 : Int) * 289772926615080490101637120000 * 28977292661508049010163712 := rfl
  have hBridge57 : ((q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.lo)) = N3.frac (578706531041741325634692371691) (289772926615080490101637120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1344261751415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (244750123639 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) - (1 : Rat)) = N3.frac (244750123639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1054187765894605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3420286396404537829 : Int) * (244750123639 : Int) * (1159091706460321960406548480000 : Int) = (837115518400800398708402639731 : Int) * 1054187765894605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) - (1 : Rat))) = N3.frac (837115518400800398708402639731) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (210837553178921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (211491203875000 : Int) * (1397420393013 : Int) * (28977292661508049010163712 : Int) = (36942765154724376065671875 : Int) * 210837553178921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.hi) = N3.frac (36942765154724376065671875) (28977292661508049010163712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (28977292661508049010163712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1159091706460321960406548480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((837115518400800398708402639731 : Int) * 28977292661508049010163712 + (36942765154724376065671875 : Int) * 1159091706460321960406548480000) * (1159091706460321960406548480000 : Int) = (2314826124589775441335277639731 : Int) * 1159091706460321960406548480000 * 28977292661508049010163712 := rfl
  have hBridge77 : ((q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.hi)) = N3.frac (2314826124589775441335277639731) (1159091706460321960406548480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (289772926615080490101637120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2195838539448 : Int) * 289772926615080490101637120000 ≤ (578706531041741325634692371691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276448074389811280480321929216 rfl
  have hInt80 : (578706531041741325634692371691 : Int) * 1099511627776 < ((2195838539448 : Int)+1) * 289772926615080490101637120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13324852225269209621315190783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.lo))) = N3.frac (2195838539448) 1099511627776 := root129_rdn_cert (2195838539448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1159091706460321960406548480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2195838539851 : Int)-1) * 1159091706460321960406548480000 < (2314826124589775441335277639731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35590248854985932090172768255 rfl
  have hInt84 : (2314826124589775441335277639731 : Int) * 1099511627776 ≤ (2195838539851 : Int) * 1159091706460321960406548480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123501457605336028316375711744 rfl
  have hBridge85 : (rup ((q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.hi))) = N3.frac (2195838539851) 1099511627776 := root129_rup_cert (2195838539851 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G035082F01.g.lo = N3.frac (274479817431) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2195838539448 : Int) * 137438953472 = (274479817431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.lo))) = q11EdgeS004G035082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G035082F01.g.hi = N3.frac (2195838539851) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2195838539851 : Int) * 1099511627776 = (2195838539851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G035082Y * q11EdgeS004G035082F01AtanValue.hi))) = q11EdgeS004G035082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G035082F01.l.lo = N3.frac (336065437823) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (336065437823 : Int) * 274877906944 = (336065437823 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.lo) = q11EdgeS004G035082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G035082F01.l.hi = N3.frac (1344261751415) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1344261751415 : Int) * 1099511627776 = (1344261751415 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G035082F01LogValue.hi) = q11EdgeS004G035082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G035082F01.a.lo = N3.frac (1397420393011) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1397420393011 : Int) * 1099511627776 = (1397420393011 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G035082F01AtanValue.lo = q11EdgeS004G035082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G035082F01.a.hi = N3.frac (1397420393013) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1397420393013 : Int) * 1099511627776 = (1397420393013 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G035082F01AtanValue.hi = q11EdgeS004G035082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G035082F01_exact : edge (q11EdgeS004G035082X + frequencyEdge 1) q11EdgeS004G035082Y = q11EdgeS004G035082F01 := by
  rw [q11EdgeS004G035082F01U_exact]
  exact q11EdgeS004G035082F01AtU_exact

end Li2Lean.P0.Q11Data
end
