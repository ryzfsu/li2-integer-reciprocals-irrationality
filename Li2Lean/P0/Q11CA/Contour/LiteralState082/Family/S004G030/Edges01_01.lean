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
def q11EdgeS004G030082P01U : Rat := ((4735551237328416675887 : Rat) / 3152986981476739002500)
def q11EdgeS004G030082P01LogArgument : Rat := ((30986268095268115668129704357438666807236769 : Rat) / 9941326905361798097662132981504695006250000)
def q11EdgeS004G030082P01AtanArgument : Rat := ((4735551237328416675887 : Rat) / 2925888339275000000000)
theorem q11EdgeS004G030082P01U_exact : q11EdgeS004G030082X - pinnedEdge 1 = q11EdgeS004G030082P01U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (12 : Int) * 6305973962953478005000) * (3152986981476739002500 : Int) = (4735551237328416675887 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 1) = N3.frac (4735551237328416675887) (3152986981476739002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P01U = N3.frac (4735551237328416675887) (3152986981476739002500) := rfl
  have hInt9 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4735551237328416675887 : Int) * 3152986981476739002500 = (4735551237328416675887 : Int) * 3152986981476739002500 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 1) = q11EdgeS004G030082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P01LogArgument_exact : q11EdgeS004G030082P01U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P01LogArgument := by
  have hBridge1 : q11EdgeS004G030082P01U = N3.frac (4735551237328416675887) (3152986981476739002500) := rfl
  have hInt2 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4735551237328416675887 : Int) * (4735551237328416675887 : Int) * (9941326905361798097662132981504695006250000 : Int) = (22425445521362698160604079357438666807236769 : Int) * 3152986981476739002500 * 3152986981476739002500 := rfl
  have hBridge6 : (q11EdgeS004G030082P01U * q11EdgeS004G030082P01U) = N3.frac (22425445521362698160604079357438666807236769) (9941326905361798097662132981504695006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01U ^ 2) = (q11EdgeS004G030082P01U * q11EdgeS004G030082P01U) := pow_two q11EdgeS004G030082P01U
  have hBridge8 : (q11EdgeS004G030082P01U ^ 2) = N3.frac (22425445521362698160604079357438666807236769) (9941326905361798097662132981504695006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22425445521362698160604079357438666807236769 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 9941326905361798097662132981504695006250000) * (9941326905361798097662132981504695006250000 : Int) = (30986268095268115668129704357438666807236769 : Int) * 9941326905361798097662132981504695006250000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P01U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (30986268095268115668129704357438666807236769) (9941326905361798097662132981504695006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P01LogArgument = N3.frac (30986268095268115668129704357438666807236769) (9941326905361798097662132981504695006250000) := rfl
  have hInt23 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30986268095268115668129704357438666807236769 : Int) * 9941326905361798097662132981504695006250000 = (30986268095268115668129704357438666807236769 : Int) * 9941326905361798097662132981504695006250000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P01U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P01AtanArgument_exact : q11EdgeS004G030082P01U / q11EdgeS004G030082Y = q11EdgeS004G030082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P01U = N3.frac (4735551237328416675887) (3152986981476739002500) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4735551237328416675887 : Int) * 1261194792590695601 * (2925888339275000000000 : Int) = (4735551237328416675887 : Int) * 3152986981476739002500 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P01U / q11EdgeS004G030082Y) = N3.frac (4735551237328416675887) (2925888339275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P01AtanArgument = N3.frac (4735551237328416675887) (2925888339275000000000) := rfl
  have hInt10 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4735551237328416675887 : Int) * 2925888339275000000000 = (4735551237328416675887 : Int) * 2925888339275000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P01U / q11EdgeS004G030082Y) = q11EdgeS004G030082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P01LogK : Int := 2
def q11EdgeS004G030082P01LogDown : Rat := ((856770992355 : Rat) / 1099511627776)
def q11EdgeS004G030082P01LogUp : Rat := ((214192748089 : Rat) / 274877906944)
def q11EdgeS004G030082P01LogY : Rat := ((-242740635421 : Rat) / 1956282620131)
theorem q11EdgeS004G030082P01LogK_exact : logRed q11EdgeS004G030082P01LogArgument = q11EdgeS004G030082P01LogK := by
  have hBridge1 : q11EdgeS004G030082P01LogArgument = N3.frac (30986268095268115668129704357438666807236769) (9941326905361798097662132981504695006250000) := rfl
  have hInt2 : (9941326905361798097662132981504695006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2110626896257038007245122088929140660362671 : Int) * 30986268095268115668129704357438666807236769 + (6578644026003295680755006547360831619999985 : Int) * 9941326905361798097662132981504695006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P01LogArgument.num = (30986268095268115668129704357438666807236769 : Int) ∧ q11EdgeS004G030082P01LogArgument.den = (9941326905361798097662132981504695006250000 : Nat) := N3.canonical hInt2 (-2110626896257038007245122088929140660362671) (6578644026003295680755006547360831619999985) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 30986268095268115668129704357438666807236769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30986268095268115668129704357438666807236769 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30986268095268115668129704357438666807236769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 9941326905361798097662132981504695006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9941326905361798097662132981504695006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9941326905361798097662132981504695006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30986268095268115668129704357438666807236769 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (30986268095268115668129704357438666807236769 : Int) * 9941326905361798097662132981504695006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P01LogArgument / pow2z (2 : Int)) = N3.frac (30986268095268115668129704357438666807236769) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30986268095268115668129704357438666807236769 : Int) * 3 ≤ (4 : Int) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66102426199984422558205014631759119678289693 rfl
  have hBridge42 : (q11EdgeS004G030082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt45 : (2 : Int) * 39765307621447192390648531926018780025000000 ≤ (30986268095268115668129704357438666807236769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13428189042909962223092049220278440371710307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30986268095268115668129704357438666807236769 : Int) - (Nat.log2 9941326905361798097662132981504695006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G030082P01LogDown_exact : rdn (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK) = q11EdgeS004G030082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogArgument = N3.frac (30986268095268115668129704357438666807236769) (9941326905361798097662132981504695006250000) := rfl
  have hInt10 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30986268095268115668129704357438666807236769 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (30986268095268115668129704357438666807236769 : Int) * 9941326905361798097662132981504695006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK) = N3.frac (30986268095268115668129704357438666807236769) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39765307621447192390648531926018780025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (856770992355 : Int) * 39765307621447192390648531926018780025000000 ≤ (30986268095268115668129704357438666807236769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2625195652993523266019068922498990953895744 rfl
  have hInt18 : (30986268095268115668129704357438666807236769 : Int) * 1099511627776 < ((856770992355 : Int)+1) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37140111968453669124629463003519789071104255 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK)) = N3.frac (856770992355) 1099511627776 := root129_rdn_cert (856770992355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P01LogDown = N3.frac (856770992355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856770992355 : Int) * 1099511627776 = (856770992355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK)) = q11EdgeS004G030082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P01LogUp_exact : rup (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK) = q11EdgeS004G030082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G030082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogArgument = N3.frac (30986268095268115668129704357438666807236769) (9941326905361798097662132981504695006250000) := rfl
  have hInt10 : (9941326905361798097662132981504695006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30986268095268115668129704357438666807236769 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (30986268095268115668129704357438666807236769 : Int) * 9941326905361798097662132981504695006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK) = N3.frac (30986268095268115668129704357438666807236769) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39765307621447192390648531926018780025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((856770992356 : Int)-1) * 39765307621447192390648531926018780025000000 < (30986268095268115668129704357438666807236769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625195652993523266019068922498990953895743 rfl
  have hInt18 : (30986268095268115668129704357438666807236769 : Int) * 1099511627776 ≤ (856770992356 : Int) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37140111968453669124629463003519789071104256 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK)) = N3.frac (856770992356) 1099511627776 := root129_rup_cert (856770992356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P01LogUp = N3.frac (214192748089) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856770992356 : Int) * 274877906944 = (214192748089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P01LogArgument / pow2z q11EdgeS004G030082P01LogK)) = q11EdgeS004G030082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P01LogY_exact : logCoordinate q11EdgeS004G030082P01LogDown = q11EdgeS004G030082P01LogY := by
  have hBridge1 : q11EdgeS004G030082P01LogDown = N3.frac (856770992355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((856770992355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-242740635421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P01LogDown - (1 : Rat)) = N3.frac (-242740635421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((856770992355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1956282620131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P01LogDown + (1 : Rat)) = N3.frac (1956282620131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-242740635421 : Int) * 1099511627776 * (1956282620131 : Int) = (-242740635421 : Int) * 1099511627776 * (1956282620131 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P01LogDown - (1 : Rat)) / (q11EdgeS004G030082P01LogDown + (1 : Rat))) = N3.frac (-242740635421) (1956282620131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P01LogDown = ((q11EdgeS004G030082P01LogDown - (1 : Rat)) / (q11EdgeS004G030082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P01LogDown = N3.frac (-242740635421) (1956282620131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt23 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-242740635421 : Int) * 1956282620131 = (-242740635421 : Int) * 1956282620131 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P01LogDown = q11EdgeS004G030082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P01LogH0 : Rat := ((408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084 : Rat) / 406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495)
def q11EdgeS004G030082P01LogH1 : Rat := ((35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629 : Rat) / 106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295)
def q11EdgeS004G030082P01LogH2 : Rat := ((5610894912671042096249491544325564596775123663779896845583096286157965343904 : Rat) / 27745642020529721617636988362104185049185108659816614374241850758118897819095)
def q11EdgeS004G030082P01LogH3 : Rat := ((209651551021844397242060042403326797606341192324137 : Rat) / 1449978561471420881999227783106834538209244209812179)
def q11EdgeS004G030082P01LogH4 : Rat := ((42627765732854032469653940 : Rat) / 378877127292834434199258939)
def q11EdgeS004G030082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P01LogP1 : Rat := ((58923016084590839847241 : Rat) / 3827041689826610446457161)
def q11EdgeS004G030082P01LogP2 : Rat := ((3471921824504950826700448183773575768215312081 : Rat) / 14646248095670917999992199829361965032416608179921)
def q11EdgeS004G030082P01LogP3 : Rat := ((204576105509747192659722804139394902273710505125667185017135181818521 : Rat) / 56051802061676205288155532044654919291283047797609321968165355066906864281)
def q11EdgeS004G030082P01LogP4 : Rat := ((12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561 : Rat) / 214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241)
def q11EdgeS004G030082P01LogP5 : Rat := ((710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201 : Rat) / 820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801)
def q11EdgeS004G030082P01LogP6 : Rat := ((41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441 : Rat) / 3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961)
theorem q11EdgeS004G030082P01LogH6_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 6 0 = q11EdgeS004G030082P01LogH6 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P01LogH5_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 5 1 = q11EdgeS004G030082P01LogH5 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58923016084590839847241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827041689826610446457161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH6)) = q11EdgeS004G030082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 5 0 q11EdgeS004G030082P01LogH6 q11EdgeS004G030082P01LogH5 q11EdgeS004G030082P01LogH6_exact hBridge32
theorem q11EdgeS004G030082P01LogH4_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 4 2 = q11EdgeS004G030082P01LogH4 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH4 = N3.frac (42627765732854032469653940) (378877127292834434199258939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42097458588092714911028771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58923016084590839847241 : Int) * (1 : Int) * (42097458588092714911028771 : Int) = (58923016084590839847241 : Int) * 3827041689826610446457161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH5) = N3.frac (58923016084590839847241) (42097458588092714911028771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42097458588092714911028771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378877127292834434199258939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42097458588092714911028771 + (58923016084590839847241 : Int) * 9) * (378877127292834434199258939 : Int) = (42627765732854032469653940 : Int) * 9 * 42097458588092714911028771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH5)) = N3.frac (42627765732854032469653940) (378877127292834434199258939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378877127292834434199258939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378877127292834434199258939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42627765732854032469653940 : Int) * 378877127292834434199258939 = (42627765732854032469653940 : Int) * 378877127292834434199258939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH5)) = q11EdgeS004G030082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 4 1 q11EdgeS004G030082P01LogH5 q11EdgeS004G030082P01LogH4 q11EdgeS004G030082P01LogH5_exact hBridge32
theorem q11EdgeS004G030082P01LogH3_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 3 3 = q11EdgeS004G030082P01LogH3 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH3 = N3.frac (209651551021844397242060042403326797606341192324137) (1449978561471420881999227783106834538209244209812179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P01LogH4 = N3.frac (42627765732854032469653940) (378877127292834434199258939) := rfl
  have hInt19 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378877127292834434199258939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1449978561471420881999227783106834538209244209812179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58923016084590839847241 : Int) * (42627765732854032469653940 : Int) * (1449978561471420881999227783106834538209244209812179 : Int) = (2511756525927128385027501959493292147877733779540 : Int) * 3827041689826610446457161 * 378877127292834434199258939 := rfl
  have hBridge23 : ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH4) = N3.frac (2511756525927128385027501959493292147877733779540) (1449978561471420881999227783106834538209244209812179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1449978561471420881999227783106834538209244209812179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1449978561471420881999227783106834538209244209812179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1449978561471420881999227783106834538209244209812179 + (2511756525927128385027501959493292147877733779540 : Int) * 7) * (1449978561471420881999227783106834538209244209812179 : Int) = (209651551021844397242060042403326797606341192324137 : Int) * 7 * 1449978561471420881999227783106834538209244209812179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH4)) = N3.frac (209651551021844397242060042403326797606341192324137) (1449978561471420881999227783106834538209244209812179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1449978561471420881999227783106834538209244209812179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1449978561471420881999227783106834538209244209812179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209651551021844397242060042403326797606341192324137 : Int) * 1449978561471420881999227783106834538209244209812179 = (209651551021844397242060042403326797606341192324137 : Int) * 1449978561471420881999227783106834538209244209812179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH4)) = q11EdgeS004G030082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 3 2 q11EdgeS004G030082P01LogH4 q11EdgeS004G030082P01LogH3 q11EdgeS004G030082P01LogH4_exact hBridge32
theorem q11EdgeS004G030082P01LogH2_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 2 4 = q11EdgeS004G030082P01LogH2 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH2 = N3.frac (5610894912671042096249491544325564596775123663779896845583096286157965343904) (27745642020529721617636988362104185049185108659816614374241850758118897819095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P01LogH3 = N3.frac (209651551021844397242060042403326797606341192324137) (1449978561471420881999227783106834538209244209812179) := rfl
  have hInt19 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1449978561471420881999227783106834538209244209812179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5549128404105944323527397672420837009837021731963322874848370151623779563819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58923016084590839847241 : Int) * (209651551021844397242060042403326797606341192324137 : Int) * (5549128404105944323527397672420837009837021731963322874848370151623779563819 : Int) = (12353301713019554544418774380945517387620386363314794146945226906837156017 : Int) * 3827041689826610446457161 * 1449978561471420881999227783106834538209244209812179 := rfl
  have hBridge23 : ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH3) = N3.frac (12353301713019554544418774380945517387620386363314794146945226906837156017) (5549128404105944323527397672420837009837021731963322874848370151623779563819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5549128404105944323527397672420837009837021731963322874848370151623779563819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27745642020529721617636988362104185049185108659816614374241850758118897819095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5549128404105944323527397672420837009837021731963322874848370151623779563819 + (12353301713019554544418774380945517387620386363314794146945226906837156017 : Int) * 5) * (27745642020529721617636988362104185049185108659816614374241850758118897819095 : Int) = (5610894912671042096249491544325564596775123663779896845583096286157965343904 : Int) * 5 * 5549128404105944323527397672420837009837021731963322874848370151623779563819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH3)) = N3.frac (5610894912671042096249491544325564596775123663779896845583096286157965343904) (27745642020529721617636988362104185049185108659816614374241850758118897819095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27745642020529721617636988362104185049185108659816614374241850758118897819095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27745642020529721617636988362104185049185108659816614374241850758118897819095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5610894912671042096249491544325564596775123663779896845583096286157965343904 : Int) * 27745642020529721617636988362104185049185108659816614374241850758118897819095 = (5610894912671042096249491544325564596775123663779896845583096286157965343904 : Int) * 27745642020529721617636988362104185049185108659816614374241850758118897819095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH3)) = q11EdgeS004G030082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 2 3 q11EdgeS004G030082P01LogH3 q11EdgeS004G030082P01LogH2 q11EdgeS004G030082P01LogH3_exact hBridge32
theorem q11EdgeS004G030082P01LogH1_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 1 5 = q11EdgeS004G030082P01LogH1 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH1 = N3.frac (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629) (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P01LogH2 = N3.frac (5610894912671042096249491544325564596775123663779896845583096286157965343904) (27745642020529721617636988362104185049185108659816614374241850758118897819095) := rfl
  have hInt19 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27745642020529721617636988362104185049185108659816614374241850758118897819095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58923016084590839847241 : Int) * (5610894912671042096249491544325564596775123663779896845583096286157965343904 : Int) * (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) = (330610851188264729131437728890549571671234823938721561894890245324697512898855350018523611390568864 : Int) * 3827041689826610446457161 * 27745642020529721617636988362104185049185108659816614374241850758118897819095 := rfl
  have hBridge23 : ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH2) = N3.frac (330610851188264729131437728890549571671234823938721561894890245324697512898855350018523611390568864) (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 + (330610851188264729131437728890549571671234823938721561894890245324697512898855350018523611390568864 : Int) * 3) * (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) = (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629 : Int) * 3 * 106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH2)) = N3.frac (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629) (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629 : Int) * 106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 = (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629 : Int) * 106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH2)) = q11EdgeS004G030082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 1 4 q11EdgeS004G030082P01LogH2 q11EdgeS004G030082P01LogH1 q11EdgeS004G030082P01LogH2_exact hBridge32
theorem q11EdgeS004G030082P01LogH0_exact : hsum (q11EdgeS004G030082P01LogY ^ 2) 0 6 = q11EdgeS004G030082P01LogH0 := by
  have hBridge1 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt2 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge6 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge8 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P01LogH0 = N3.frac (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084) (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P01LogH1 = N3.frac (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629) (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295) := rfl
  have hInt19 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58923016084590839847241 : Int) * (35725187092379023406495408370403444380050641309836870979288289567314620040693730094404503182138998629 : Int) * (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) = (2105035773669266254089458784626196893303460430457082136988184818047760876428997736961980820095849838909218453185587068432589 : Int) * 3827041689826610446457161 * 106183728723572276032091911924538684425138219457694448252180197965969767583384624233157938712245289295 := rfl
  have hBridge23 : ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH1) = N3.frac (2105035773669266254089458784626196893303460430457082136988184818047760876428997736961980820095849838909218453185587068432589) (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 + (2105035773669266254089458784626196893303460430457082136988184818047760876428997736961980820095849838909218453185587068432589 : Int) * 1) * (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) = (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084 : Int) * 1 * 406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH1)) = N3.frac (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084) (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084 : Int) * 406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 = (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084 : Int) * 406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P01LogY ^ 2) * q11EdgeS004G030082P01LogH1)) = q11EdgeS004G030082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 0 5 q11EdgeS004G030082P01LogH1 q11EdgeS004G030082P01LogH0 q11EdgeS004G030082P01LogH1_exact hBridge32
theorem q11EdgeS004G030082P01LogP0_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P01LogP0 := by
  have hBridge1 : q11EdgeS004G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P01LogP1_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P01LogP1 := by
  have hBridge1 : q11EdgeS004G030082P01LogP1 = N3.frac (58923016084590839847241) (3827041689826610446457161) := rfl
  have hBridge2 : q11EdgeS004G030082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt4 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge8 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge10 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (58923016084590839847241 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1 * 3827041689826610446457161 := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogP0 * (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58923016084590839847241 : Int) * 3827041689826610446457161 = (58923016084590839847241 : Int) * 3827041689826610446457161 := rfl
  have hBridge19 : (q11EdgeS004G030082P01LogP0 * (q11EdgeS004G030082P01LogY ^ 2)) = q11EdgeS004G030082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 0 q11EdgeS004G030082P01LogP0 q11EdgeS004G030082P01LogP1 q11EdgeS004G030082P01LogP0_exact hBridge19
theorem q11EdgeS004G030082P01LogP2_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P01LogP2 := by
  have hBridge1 : q11EdgeS004G030082P01LogP2 = N3.frac (3471921824504950826700448183773575768215312081) (14646248095670917999992199829361965032416608179921) := rfl
  have hBridge2 : q11EdgeS004G030082P01LogP1 = N3.frac (58923016084590839847241) (3827041689826610446457161) := rfl
  have hBridge3 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt4 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge8 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge10 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge9.trans hBridge8
  have hInt11 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14646248095670917999992199829361965032416608179921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58923016084590839847241 : Int) * (58923016084590839847241 : Int) * (14646248095670917999992199829361965032416608179921 : Int) = (3471921824504950826700448183773575768215312081 : Int) * 3827041689826610446457161 * 3827041689826610446457161 := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogP1 * (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (3471921824504950826700448183773575768215312081) (14646248095670917999992199829361965032416608179921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14646248095670917999992199829361965032416608179921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14646248095670917999992199829361965032416608179921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3471921824504950826700448183773575768215312081 : Int) * 14646248095670917999992199829361965032416608179921 = (3471921824504950826700448183773575768215312081 : Int) * 14646248095670917999992199829361965032416608179921 := rfl
  have hBridge19 : (q11EdgeS004G030082P01LogP1 * (q11EdgeS004G030082P01LogY ^ 2)) = q11EdgeS004G030082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 1 q11EdgeS004G030082P01LogP1 q11EdgeS004G030082P01LogP2 q11EdgeS004G030082P01LogP1_exact hBridge19
theorem q11EdgeS004G030082P01LogP3_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P01LogP3 := by
  have hBridge1 : q11EdgeS004G030082P01LogP3 = N3.frac (204576105509747192659722804139394902273710505125667185017135181818521) (56051802061676205288155532044654919291283047797609321968165355066906864281) := rfl
  have hBridge2 : q11EdgeS004G030082P01LogP2 = N3.frac (3471921824504950826700448183773575768215312081) (14646248095670917999992199829361965032416608179921) := rfl
  have hBridge3 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt4 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge8 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge10 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge9.trans hBridge8
  have hInt11 : (14646248095670917999992199829361965032416608179921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56051802061676205288155532044654919291283047797609321968165355066906864281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3471921824504950826700448183773575768215312081 : Int) * (58923016084590839847241 : Int) * (56051802061676205288155532044654919291283047797609321968165355066906864281 : Int) = (204576105509747192659722804139394902273710505125667185017135181818521 : Int) * 14646248095670917999992199829361965032416608179921 * 3827041689826610446457161 := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogP2 * (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (204576105509747192659722804139394902273710505125667185017135181818521) (56051802061676205288155532044654919291283047797609321968165355066906864281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56051802061676205288155532044654919291283047797609321968165355066906864281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56051802061676205288155532044654919291283047797609321968165355066906864281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204576105509747192659722804139394902273710505125667185017135181818521 : Int) * 56051802061676205288155532044654919291283047797609321968165355066906864281 = (204576105509747192659722804139394902273710505125667185017135181818521 : Int) * 56051802061676205288155532044654919291283047797609321968165355066906864281 := rfl
  have hBridge19 : (q11EdgeS004G030082P01LogP2 * (q11EdgeS004G030082P01LogY ^ 2)) = q11EdgeS004G030082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 2 q11EdgeS004G030082P01LogP2 q11EdgeS004G030082P01LogP3 q11EdgeS004G030082P01LogP2_exact hBridge19
theorem q11EdgeS004G030082P01LogP4_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P01LogP4 := by
  have hBridge1 : q11EdgeS004G030082P01LogP4 = N3.frac (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561) (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241) := rfl
  have hBridge2 : q11EdgeS004G030082P01LogP3 = N3.frac (204576105509747192659722804139394902273710505125667185017135181818521) (56051802061676205288155532044654919291283047797609321968165355066906864281) := rfl
  have hBridge3 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt4 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge8 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge10 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge9.trans hBridge8
  have hInt11 : (56051802061676205288155532044654919291283047797609321968165355066906864281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204576105509747192659722804139394902273710505125667185017135181818521 : Int) * (58923016084590839847241 : Int) * (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 : Int) = (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561 : Int) * 56051802061676205288155532044654919291283047797609321968165355066906864281 * 3827041689826610446457161 := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogP3 * (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561) (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561 : Int) * 214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 = (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561 : Int) * 214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 := rfl
  have hBridge19 : (q11EdgeS004G030082P01LogP3 * (q11EdgeS004G030082P01LogY ^ 2)) = q11EdgeS004G030082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 3 q11EdgeS004G030082P01LogP3 q11EdgeS004G030082P01LogP4 q11EdgeS004G030082P01LogP3_exact hBridge19
theorem q11EdgeS004G030082P01LogP5_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P01LogP5 := by
  have hBridge1 : q11EdgeS004G030082P01LogP5 = N3.frac (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201) (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801) := rfl
  have hBridge2 : q11EdgeS004G030082P01LogP4 = N3.frac (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561) (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241) := rfl
  have hBridge3 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt4 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge8 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge10 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge9.trans hBridge8
  have hInt11 : (214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12054241155473786566791231257034746822792576510409025222414366280998707886884865708224550561 : Int) * (58923016084590839847241 : Int) * (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 : Int) = (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201 : Int) * 214512583279943991984024064494017544293208524156958481317535753466605591077544695420521088307566241 * 3827041689826610446457161 := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogP4 * (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201) (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201 : Int) * 820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 = (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201 : Int) * 820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 := rfl
  have hBridge19 : (q11EdgeS004G030082P01LogP4 * (q11EdgeS004G030082P01LogY ^ 2)) = q11EdgeS004G030082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 4 q11EdgeS004G030082P01LogP4 q11EdgeS004G030082P01LogP5 q11EdgeS004G030082P01LogP4_exact hBridge19
theorem q11EdgeS004G030082P01LogP6_exact : (q11EdgeS004G030082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P01LogP6 := by
  have hBridge1 : q11EdgeS004G030082P01LogP6 = N3.frac (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441) (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961) := rfl
  have hBridge2 : q11EdgeS004G030082P01LogP5 = N3.frac (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201) (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801) := rfl
  have hBridge3 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hInt4 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge8 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge10 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge9.trans hBridge8
  have hInt11 : (820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (710272245491518796518329167014524694105719597738039462601522254996793148624803692630700679751876415854787120852201 : Int) * (58923016084590839847241 : Int) * (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 : Int) = (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441 : Int) * 820948599204748357143655349951606865253054093487027094935349701622216059445832837472391310945798963297484605899328776301801 * 3827041689826610446457161 := rfl
  have hBridge15 : (q11EdgeS004G030082P01LogP5 * (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441) (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441 : Int) * 3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 = (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441 : Int) * 3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 := rfl
  have hBridge19 : (q11EdgeS004G030082P01LogP5 * (q11EdgeS004G030082P01LogY ^ 2)) = q11EdgeS004G030082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01LogY ^ 2) 5 q11EdgeS004G030082P01LogP5 q11EdgeS004G030082P01LogP6 q11EdgeS004G030082P01LogP5_exact hBridge19
def q11EdgeS004G030082P01LogPositive : QI := ⟨((624986399709 : Rat) / 549755813888), ((1249972799427 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082P01LogPositive_exact : logPos q11EdgeS004G030082P01LogArgument q11EdgeS004G030082P01LogK = q11EdgeS004G030082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P01LogArgument q11EdgeS004G030082P01LogK q11EdgeS004G030082P01LogDown q11EdgeS004G030082P01LogUp q11EdgeS004G030082P01LogY q11EdgeS004G030082P01LogH0 q11EdgeS004G030082P01LogP6 q11EdgeS004G030082P01LogPositive
    q11EdgeS004G030082P01LogDown_exact q11EdgeS004G030082P01LogUp_exact q11EdgeS004G030082P01LogY_exact q11EdgeS004G030082P01LogH0_exact q11EdgeS004G030082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P01LogDown = N3.frac (856770992355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P01LogUp = N3.frac (214192748089) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G030082P01LogY = N3.frac (-242740635421) (1956282620131) := rfl
  have hBridge7 : q11EdgeS004G030082P01LogH0 = N3.frac (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084) (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495) := rfl
  have hBridge8 : q11EdgeS004G030082P01LogP6 = N3.frac (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441) (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (856770992355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856770992354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1956282620131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1956282620130 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-242740635421 : Int) * 1 < (0 : Int) * 1956282620131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242740635420 rfl
  have hBridge16 : q11EdgeS004G030082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082P01LogY) = N3.frac (242740635421) (1956282620131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-242740635421) (1956282620131))
  have hInt18 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-242740635421 : Int) * (408474592380019703040198857010671595193565236706535494129986287121044710302116252285795679738266336671164098373353331337824084 : Int) * (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) = (-99153382107659947420477596056968343595241715048560699148603086905778941720086563960865186992243385532492287166910340143490570161677279364 : Int) * 1956282620131 * 406369556606350436786109398226045398300261776276078411992998102302996949425687254548833698918170486832254879920167744269391495 := rfl
  have hBridge22 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0) = N3.frac (-99153382107659947420477596056968343595241715048560699148603086905778941720086563960865186992243385532492287166910340143490570161677279364) (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99153382107659947420477596056968343595241715048560699148603086905778941720086563960865186992243385532492287166910340143490570161677279364 : Int) * (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) = (-198306764215319894840955192113936687190483430097121398297206173811557883440173127921730373984486771064984574333820680286981140323354558728 : Int) * 1 * 794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) = N3.frac (-198306764215319894840955192113936687190483430097121398297206173811557883440173127921730373984486771064984574333820680286981140323354558728) (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6146257567294184513957881739171230805994019606930363904861247103137765349019917991362619906156371047836848107344665363889299216362067084565003234526436245571891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242740635421 : Int) * (41851382945535215677863563725499130580101912400206154893728135519278305206436677575099722848187083087643287653697044322723772644578627441 : Int) * (6146257567294184513957881739171230805994019606930363904861247103137765349019917991362619906156371047836848107344665363889299216362067084565003234526436245571891 : Int) = (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * 1956282620131 * 3141804514361328897650047953490009804455978003089671566195532692493148339836150851682199244087749931991601942593430344644967423578897997916153646961 := rfl
  have hBridge32 : ((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) = N3.frac (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661) (6146257567294184513957881739171230805994019606930363904861247103137765349019917991362619906156371047836848107344665363889299216362067084565003234526436245571891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1956282620131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-242740635421 : Int) * (-242740635421 : Int) * (3827041689826610446457161 : Int) = (58923016084590839847241 : Int) * 1956282620131 * 1956282620131 := rfl
  have hBridge37 : (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) = N3.frac (58923016084590839847241) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082P01LogY ^ 2) = (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogY) := pow_two q11EdgeS004G030082P01LogY
  have hBridge39 : (q11EdgeS004G030082P01LogY ^ 2) = N3.frac (58923016084590839847241) (3827041689826610446457161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3827041689826610446457161 - (58923016084590839847241 : Int) * 1) * (3827041689826610446457161 : Int) = (3768118673742019606609920 : Int) * 1 * 3827041689826610446457161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2)) = N3.frac (3768118673742019606609920) (3827041689826610446457161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6146257567294184513957881739171230805994019606930363904861247103137765349019917991362619906156371047836848107344665363889299216362067084565003234526436245571891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827041689826610446457161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6051626762915849823467398184873143191595572325665098312577898080329497127807765347092807565728428659224661619509702521355572812539352810689605758787362771435520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3768118673742019606609920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * 3827041689826610446457161 * (6051626762915849823467398184873143191595572325665098312577898080329497127807765347092807565728428659224661619509702521355572812539352810689605758787362771435520 : Int) = (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * 6146257567294184513957881739171230805994019606930363904861247103137765349019917991362619906156371047836848107344665363889299216362067084565003234526436245571891 * (3768118673742019606609920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))) = N3.frac (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661) (6051626762915849823467398184873143191595572325665098312577898080329497127807765347092807565728428659224661619509702521355572812539352810689605758787362771435520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6051626762915849823467398184873143191595572325665098312577898080329497127807765347092807565728428659224661619509702521355572812539352810689605758787362771435520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * (3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 : Int) = (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * 1 * 6051626762915849823467398184873143191595572325665098312577898080329497127807765347092807565728428659224661619509702521355572812539352810689605758787362771435520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2)))) = N3.frac (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661) (3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G030082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G030082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((214192748089 : Int) * 1099511627776 - (856770992355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G030082P01LogUp - q11EdgeS004G030082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (856770992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856770992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (856770992355 : Int) = (1 : Int) * 1099511627776 * (856770992355 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082P01LogUp - q11EdgeS004G030082P01LogDown) / q11EdgeS004G030082P01LogDown) = N3.frac (1) (856770992355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19970368317622304417442414010081372532265388674694824431507063665087340521765625645406264966903814575441383344382018320473390281379864275275699003998297145737216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-198306764215319894840955192113936687190483430097121398297206173811557883440173127921730373984486771064984574333820680286981140323354558728 : Int) * 3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 - (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * 794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845) * (19970368317622304417442414010081372532265388674694824431507063665087340521765625645406264966903814575441383344382018320473390281379864275275699003998297145737216 : Int) = (-4981622809194400243775265376030488019967333283238909274149339271540725681555099957116302569861069263903744066030731534732072163876583241366993382635606380954441 : Int) * 794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 * 3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) = N3.frac (-4981622809194400243775265376030488019967333283238909274149339271540725681555099957116302569861069263903744066030731534732072163876583241366993382635606380954441) (19970368317622304417442414010081372532265388674694824431507063665087340521765625645406264966903814575441383344382018320473390281379864275275699003998297145737216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19970368317622304417442414010081372532265388674694824431507063665087340521765625645406264966903814575441383344382018320473390281379864275275699003998297145737216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4981622809194400243775265376030488019967333283238909274149339271540725681555099957116302569861069263903744066030731534732072163876583241366993382635606380954441 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19970368317622304417442414010081372532265388674694824431507063665087340521765625645406264966903814575441383344382018320473390281379864275275699003998297145737216) * (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 : Int) = (10825722779756887967058748604040631652774788312698925166732135503877740462448569304733826357253302701779807857861632309241228269336703298119398680844441359202733046399892192547 : Int) * 19970368317622304417442414010081372532265388674694824431507063665087340521765625645406264966903814575441383344382018320473390281379864275275699003998297145737216 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogK : Rat) * L2.lo)) = N3.frac (10825722779756887967058748604040631652774788312698925166732135503877740462448569304733826357253302701779807857861632309241228269336703298119398680844441359202733046399892192547) (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-198306764215319894840955192113936687190483430097121398297206173811557883440173127921730373984486771064984574333820680286981140323354558728 : Int) * 3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 + (10159031289446820888576882702471184977396990554963321290298716343575215601150411693779808171609924466579054278443904738727569161207353615824367187661 : Int) * 794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845) * (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 : Int) = (-24908114045301505153772836701506365841473568207686344994119117152543913129099535555905585677515878980192465315359440091283063106626896642195281574533623670386579 : Int) * 794973700939343953029506380387251775193391601556554811831268021199417657476183558004164336809826940145159410773036534868357154143607185845 * 3025813381457924911733699092436571595797786162832549156288949040164748563903882673546403782864214329612330809754851260677786406269676405344802879393681385717760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) = N3.frac (-24908114045301505153772836701506365841473568207686344994119117152543913129099535555905585677515878980192465315359440091283063106626896642195281574533623670386579) (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (856770992355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24908114045301505153772836701506365841473568207686344994119117152543913129099535555905585677515878980192465315359440091283063106626896642195281574533623670386579 : Int) * 856770992355 + (1 : Int) * 99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080) * (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 : Int) = (-24908114045184960776711646156168097168559252868942074111849029793013358077707121397975596957540768841025481270837858551887587582501106514671631910510588137582483 : Int) * 99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 * 856770992355 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogUp - q11EdgeS004G030082P01LogDown) / q11EdgeS004G030082P01LogDown)) = N3.frac (-24908114045184960776711646156168097168559252868942074111849029793013358077707121397975596957540768841025481270837858551887587582501106514671631910510588137582483) (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24908114045184960776711646156168097168559252868942074111849029793013358077707121397975596957540768841025481270837858551887587582501106514671631910510588137582483 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080) * (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 : Int) = (10825722779831945992644341294237676595196876715194622758916232836969211044874969396311050067979300029102510428680041014716767197399679169717458230698838409101117044320880558813 : Int) * 99851841588111522087212070050406862661326943373474122157535318325436702608828128227031324834519072877206916721910091602366951406899321376378495019991485728686080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogUp - q11EdgeS004G030082P01LogDown) / q11EdgeS004G030082P01LogDown)) + ((q11EdgeS004G030082P01LogK : Rat) * L2.hi)) = N3.frac (10825722779831945992644341294237676595196876715194622758916232836969211044874969396311050067979300029102510428680041014716767197399679169717458230698838409101117044320880558813) (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1249972799418 : Int) * 9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 ≤ (10825722779756887967058748604040631652774788312698925166732135503877740462448569304733826357253302701779807857861632309241228269336703298119398680844441359202733046399892192547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463241689029141344295957439082821717899401922509366129901396662043757224437928471901852901338021214220295561043006783574528341905400352973908633789144091132801258265585385472 rfl
  have hInt115 : (10825722779756887967058748604040631652774788312698925166732135503877740462448569304733826357253302701779807857861632309241228269336703298119398680844441359202733046399892192547 : Int) * 1099511627776 < ((1249972799418 : Int)+1) * 9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9059371987815600676045159470936753654923068110513907543874783445591426358709895646429228950098505358694487604117181090491533765838751847379570276656210916867198741734414614527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogK : Rat) * L2.lo))) = N3.frac (1249972799418) 1099511627776 := root129_rdn_cert (1249972799418 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1249972799427 : Int)-1) * 9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 < (10825722779831945992644341294237676595196876715194622758916232836969211044874969396311050067979300029102510428680041014716767197399679169717458230698838409101117044320880558813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6809504163538879593846784986464834220735562077303850508315246186232232965164044912497470175455992310950502503220274736422798699347004813536001475010788973149319686154132389887 rfl
  have hInt119 : (10825722779831945992644341294237676595196876715194622758916232836969211044874969396311050067979300029102510428680041014716767197399679169717458230698838409101117044320880558813 : Int) * 1099511627776 ≤ (1249972799427 : Int) * 9522613676844742020341116910019575372822470033023273673776180107635183583147824118331081851436526572914783165160187874066062107744152200353478910445355008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2713109513305862426494331923554741152086907955719423165460933921402950617983779205833611675980534261964280661939913137643263408397147386817477435434566034850680313845867610112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogUp - q11EdgeS004G030082P01LogDown) / q11EdgeS004G030082P01LogDown)) + ((q11EdgeS004G030082P01LogK : Rat) * L2.hi))) = N3.frac (1249972799427) 1099511627776 := root129_rup_cert (1249972799427 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082P01LogPositive.lo = N3.frac (624986399709) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G030082P01LogPositive.hi = N3.frac (1249972799427) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1249972799418 : Int) * 549755813888 = (624986399709 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogK : Rat) * L2.lo))) = q11EdgeS004G030082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1249972799427 : Int) * 1099511627776 = (1249972799427 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082P01LogY * q11EdgeS004G030082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082P01LogY) * q11EdgeS004G030082P01LogP6) / ((1 : Rat) - (q11EdgeS004G030082P01LogY ^ 2))))) + ((q11EdgeS004G030082P01LogUp - q11EdgeS004G030082P01LogDown) / q11EdgeS004G030082P01LogDown)) + ((q11EdgeS004G030082P01LogK : Rat) * L2.hi))) = q11EdgeS004G030082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082P01LogValue : QI := ⟨((624986399709 : Rat) / 549755813888), ((1249972799427 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082P01LogValue_exact : logI q11EdgeS004G030082P01LogArgument = q11EdgeS004G030082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P01LogArgument q11EdgeS004G030082P01LogK q11EdgeS004G030082P01LogPositive q11EdgeS004G030082P01LogValue q11EdgeS004G030082P01LogK_exact q11EdgeS004G030082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P01LogArgument = N3.frac (30986268095268115668129704357438666807236769) (9941326905361798097662132981504695006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9941326905361798097662132981504695006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9941326905361798097662132981504695006249999 rfl
  have hInt7 : (0 : Int) * 9941326905361798097662132981504695006250000 < (30986268095268115668129704357438666807236769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30986268095268115668129704357438666807236768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P01LogPositive.lo = N3.frac (624986399709) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G030082P01LogPositive.hi = N3.frac (1249972799427) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082P01LogValue.lo = N3.frac (624986399709) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G030082P01LogValue.hi = N3.frac (1249972799427) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (624986399709 : Int) * 549755813888 = (624986399709 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G030082P01LogPositive.lo = q11EdgeS004G030082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1249972799427 : Int) * 1099511627776 = (1249972799427 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082P01LogPositive.hi = q11EdgeS004G030082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P01AtanMagnitude : Rat := ((4735551237328416675887 : Rat) / 2925888339275000000000)
def q11EdgeS004G030082P01AtanReduced : Rat := ((2925888339275000000000 : Rat) / 4735551237328416675887)
def q11EdgeS004G030082P01AtanRatio : Rat := ((1116225441221583324113 : Rat) / 12396990813931833351774)
def q11EdgeS004G030082P01AtanDown : Rat := ((99000061407 : Rat) / 1099511627776)
def q11EdgeS004G030082P01AtanUp : Rat := ((3093751919 : Rat) / 34359738368)
def q11EdgeS004G030082P01AtanIndex : Nat := 2
theorem q11EdgeS004G030082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P01AtanArgument = q11EdgeS004G030082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P01AtanArgument = N3.frac (4735551237328416675887) (2925888339275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt5 : (0 : Int) * 2925888339275000000000 ≤ (4735551237328416675887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4735551237328416675887 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P01AtanMagnitude = N3.frac (4735551237328416675887) (2925888339275000000000) := rfl
  have hInt8 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4735551237328416675887 : Int) * 2925888339275000000000 = (4735551237328416675887 : Int) * 2925888339275000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P01AtanArgument = q11EdgeS004G030082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P01AtanMagnitude = q11EdgeS004G030082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P01AtanMagnitude = N3.frac (4735551237328416675887) (2925888339275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt5 : (1 : Int) * 2925888339275000000000 < (4735551237328416675887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1809662898053416675886 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2925888339275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2925888339275000000000 * (4735551237328416675887 : Int) = (2925888339275000000000 : Int) * 1 * (4735551237328416675887 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G030082P01AtanMagnitude) = N3.frac (2925888339275000000000) (4735551237328416675887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G030082P01AtanReduced = N3.frac (2925888339275000000000) (4735551237328416675887) := rfl
  have hInt14 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2925888339275000000000 : Int) * 4735551237328416675887 = (2925888339275000000000 : Int) * 4735551237328416675887 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G030082P01AtanMagnitude) = q11EdgeS004G030082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G030082P01AtanIndex_exact : atIdx q11EdgeS004G030082P01AtanReduced = q11EdgeS004G030082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P01AtanReduced = N3.frac (2925888339275000000000) (4735551237328416675887) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4735551237328416675887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735551237328416675886 rfl
  have hInt12 : (1 : Int) * 4735551237328416675887 ≤ (2925888339275000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18671555476871583324113 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4735551237328416675887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735551237328416675886 rfl
  have hInt24 : (3 : Int) * 4735551237328416675887 ≤ (2925888339275000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9200453002214749972339 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4735551237328416675887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735551237328416675886 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2925888339275000000000 : Int) * 8 < (5 : Int) * 4735551237328416675887 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270649472442083379434 rfl
  have hBridge37 : q11EdgeS004G030082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G030082P01AtanIndex]
theorem q11EdgeS004G030082P01AtanRatio_exact : (q11EdgeS004G030082P01AtanReduced - (q11EdgeS004G030082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P01AtanReduced * ((q11EdgeS004G030082P01AtanIndex : Rat) / 4)) = q11EdgeS004G030082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P01AtanReduced = N3.frac (2925888339275000000000) (4735551237328416675887) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G030082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G030082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9471102474656833351774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2925888339275000000000 : Int) * 2 - (1 : Int) * 4735551237328416675887) * (9471102474656833351774 : Int) = (1116225441221583324113 : Int) * 4735551237328416675887 * 2 := rfl
  have hBridge16 : (q11EdgeS004G030082P01AtanReduced - ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1116225441221583324113) (9471102474656833351774) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2925888339275000000000 : Int) * (1 : Int) * (4735551237328416675887 : Int) = (1462944169637500000000 : Int) * 4735551237328416675887 * 2 := rfl
  have hBridge22 : (q11EdgeS004G030082P01AtanReduced * ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1462944169637500000000) (4735551237328416675887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4735551237328416675887 + (1462944169637500000000 : Int) * 1) * (4735551237328416675887 : Int) = (6198495406965916675887 : Int) * 1 * 4735551237328416675887 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P01AtanReduced * ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6198495406965916675887) (4735551237328416675887) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9471102474656833351774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4735551237328416675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12396990813931833351774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6198495406965916675887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1116225441221583324113 : Int) * 4735551237328416675887 * (12396990813931833351774 : Int) = (1116225441221583324113 : Int) * 9471102474656833351774 * (6198495406965916675887 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P01AtanReduced - ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P01AtanReduced * ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1116225441221583324113) (12396990813931833351774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P01AtanRatio = N3.frac (1116225441221583324113) (12396990813931833351774) := rfl
  have hInt35 : (12396990813931833351774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12396990813931833351774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1116225441221583324113 : Int) * 12396990813931833351774 = (1116225441221583324113 : Int) * 12396990813931833351774 := rfl
  have hBridge38 : ((q11EdgeS004G030082P01AtanReduced - ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P01AtanReduced * ((q11EdgeS004G030082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P01AtanDown_exact : rdn q11EdgeS004G030082P01AtanRatio = q11EdgeS004G030082P01AtanDown := by
  have hBridge1 : q11EdgeS004G030082P01AtanRatio = N3.frac (1116225441221583324113) (12396990813931833351774) := rfl
  have hInt2 : 0 < (12396990813931833351774 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99000061407 : Int) * 12396990813931833351774 ≤ (1116225441221583324113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1260477661784988976670 rfl
  have hInt4 : (1116225441221583324113 : Int) * 1099511627776 < ((99000061407 : Int)+1) * 12396990813931833351774 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11136513152146844375103 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P01AtanRatio) = N3.frac (99000061407) 1099511627776 := root129_rdn_cert (99000061407 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99000061407 : Int) * 1099511627776 = (99000061407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P01AtanRatio) = q11EdgeS004G030082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P01AtanUp_exact : rup q11EdgeS004G030082P01AtanRatio = q11EdgeS004G030082P01AtanUp := by
  have hBridge1 : q11EdgeS004G030082P01AtanRatio = N3.frac (1116225441221583324113) (12396990813931833351774) := rfl
  have hInt2 : 0 < (12396990813931833351774 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99000061408 : Int)-1) * 12396990813931833351774 < (1116225441221583324113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260477661784988976669 rfl
  have hInt4 : (1116225441221583324113 : Int) * 1099511627776 ≤ (99000061408 : Int) * 12396990813931833351774 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11136513152146844375104 rfl
  have hBridge5 : (rup q11EdgeS004G030082P01AtanRatio) = N3.frac (99000061408) 1099511627776 := root129_rup_cert (99000061408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P01AtanUp = N3.frac (3093751919) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99000061408 : Int) * 34359738368 = (3093751919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P01AtanRatio) = q11EdgeS004G030082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P01AtanH0 : Rat := ((991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G030082P01AtanH1 : Rat := ((818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G030082P01AtanH2 : Rat := ((135264328043523941528855774200826938869111011347666382344204774167228755357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G030082P01AtanH3 : Rat := ((15975818247006433148179983806237753408883115041671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G030082P01AtanH4 : Rat := ((13209974906333612984391095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P01AtanP1 : Rat := ((9801012158589770819649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P01AtanP2 : Rat := ((96059839332824518911974778204793453284483201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P01AtanP3 : Rat := ((941483653253193008515436898803533516143080901472096606627141216449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P01AtanP4 : Rat := ((9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P01AtanP5 : Rat := ((90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P01AtanP6 : Rat := ((886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P01AtanH6_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 6 0 = q11EdgeS004G030082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P01AtanH5_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 5 1 = q11EdgeS004G030082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9801012158589770819649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH6)) = q11EdgeS004G030082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P01AtanDown ^ 2) 5 0 q11EdgeS004G030082P01AtanH6 q11EdgeS004G030082P01AtanH5 q11EdgeS004G030082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e3337b0deacaf0f : q11EdgeS004G030082P01AtanH4 = N3.frac (13209974906333612984391095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanH4_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 4 2 = q11EdgeS004G030082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH4 = N3.frac (13209974906333612984391095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e3337b0deacaf0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9801012158589770819649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9801012158589770819649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH5) = N3.frac (-9801012158589770819649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9801012158589770819649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209974906333612984391095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH5)) = N3.frac (13209974906333612984391095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209974906333612984391095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209974906333612984391095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH5)) = q11EdgeS004G030082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P01AtanDown ^ 2) 4 1 q11EdgeS004G030082P01AtanH5 q11EdgeS004G030082P01AtanH4 q11EdgeS004G030082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b8e6c151a0e1db3 : q11EdgeS004G030082P01AtanH3 = N3.frac (15975818247006433148179983806237753408883115041671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanH3_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 3 3 = q11EdgeS004G030082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH3 = N3.frac (15975818247006433148179983806237753408883115041671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b8e6c151a0e1db3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P01AtanH4 = N3.frac (13209974906333612984391095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e3337b0deacaf0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9801012158589770819649 : Int) * (13209974906333612984391095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14385680519071278865792764805908543904591847295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH4) = N3.frac (-14385680519071278865792764805908543904591847295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14385680519071278865792764805908543904591847295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15975818247006433148179983806237753408883115041671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH4)) = N3.frac (15975818247006433148179983806237753408883115041671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15975818247006433148179983806237753408883115041671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15975818247006433148179983806237753408883115041671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH4)) = q11EdgeS004G030082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P01AtanDown ^ 2) 3 2 q11EdgeS004G030082P01AtanH4 q11EdgeS004G030082P01AtanH3 q11EdgeS004G030082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7690a03fef7fe9d : q11EdgeS004G030082P01AtanH2 = N3.frac (135264328043523941528855774200826938869111011347666382344204774167228755357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanH2_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 2 4 = q11EdgeS004G030082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH2 = N3.frac (135264328043523941528855774200826938869111011347666382344204774167228755357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7690a03fef7fe9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P01AtanH3 = N3.frac (15975818247006433148179983806237753408883115041671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b8e6c151a0e1db3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9801012158589770819649 : Int) * (15975818247006433148179983806237753408883115041671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-156579188882330369811626671275557369921049742351255486231780666460593479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH3) = N3.frac (-156579188882330369811626671275557369921049742351255486231780666460593479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-156579188882330369811626671275557369921049742351255486231780666460593479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135264328043523941528855774200826938869111011347666382344204774167228755357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH3)) = N3.frac (135264328043523941528855774200826938869111011347666382344204774167228755357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135264328043523941528855774200826938869111011347666382344204774167228755357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135264328043523941528855774200826938869111011347666382344204774167228755357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH3)) = q11EdgeS004G030082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P01AtanDown ^ 2) 2 3 q11EdgeS004G030082P01AtanH3 q11EdgeS004G030082P01AtanH2 q11EdgeS004G030082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27d859deca4cb151 : q11EdgeS004G030082P01AtanH1 = N3.frac (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanH1_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 1 5 = q11EdgeS004G030082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH1 = N3.frac (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27d859deca4cb151
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P01AtanH2 = N3.frac (135264328043523941528855774200826938869111011347666382344204774167228755357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7690a03fef7fe9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9801012158589770819649 : Int) * (135264328043523941528855774200826938869111011347666382344204774167228755357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1325727323778053457707896882312635981645607964540589396573912074873197628126870074847779989609693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH2) = N3.frac (-1325727323778053457707896882312635981645607964540589396573912074873197628126870074847779989609693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1325727323778053457707896882312635981645607964540589396573912074873197628126870074847779989609693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH2)) = N3.frac (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH2)) = q11EdgeS004G030082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P01AtanDown ^ 2) 1 4 q11EdgeS004G030082P01AtanH2 q11EdgeS004G030082P01AtanH1 q11EdgeS004G030082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0dadd4f400e10c60 : q11EdgeS004G030082P01AtanH0 = N3.frac (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanH0_exact : hsum (-q11EdgeS004G030082P01AtanDown ^ 2) 0 6 = q11EdgeS004G030082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge8 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (-9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P01AtanH0 = N3.frac (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dadd4f400e10c60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P01AtanH1 = N3.frac (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27d859deca4cb151
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9801012158589770819649 : Int) * (818377826858216221348959666228339656177104417213689548239889282786935001541166001534297063501752681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2673643677119217163120903478910207509716756512587605821461419503605838033748992707140437574768143483838859359607151076323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH1) = N3.frac (-2673643677119217163120903478910207509716756512587605821461419503605838033748992707140437574768143483838859359607151076323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2673643677119217163120903478910207509716756512587605821461419503605838033748992707140437574768143483838859359607151076323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH1)) = N3.frac (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P01AtanDown ^ 2)) * q11EdgeS004G030082P01AtanH1)) = q11EdgeS004G030082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P01AtanDown ^ 2) 0 5 q11EdgeS004G030082P01AtanH1 q11EdgeS004G030082P01AtanH0 q11EdgeS004G030082P01AtanH1_exact hBridge33
theorem q11EdgeS004G030082P01AtanP0_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_271b50a5f9acb4e2 : q11EdgeS004G030082P01AtanP1 = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanP1_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP1 = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_271b50a5f9acb4e2
  have hBridge2 : q11EdgeS004G030082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge10 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9801012158589770819649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01AtanP0 * (q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9801012158589770819649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9801012158589770819649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P01AtanP0 * (q11EdgeS004G030082P01AtanDown ^ 2)) = q11EdgeS004G030082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01AtanDown ^ 2) 0 q11EdgeS004G030082P01AtanP0 q11EdgeS004G030082P01AtanP1 q11EdgeS004G030082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_59a5858f26f9ee84 : q11EdgeS004G030082P01AtanP2 = N3.frac (96059839332824518911974778204793453284483201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanP2_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP2 = N3.frac (96059839332824518911974778204793453284483201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59a5858f26f9ee84
  have hBridge2 : q11EdgeS004G030082P01AtanP1 = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_271b50a5f9acb4e2
  have hBridge3 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge10 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9801012158589770819649 : Int) * (9801012158589770819649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (96059839332824518911974778204793453284483201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01AtanP1 * (q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (96059839332824518911974778204793453284483201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96059839332824518911974778204793453284483201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (96059839332824518911974778204793453284483201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P01AtanP1 * (q11EdgeS004G030082P01AtanDown ^ 2)) = q11EdgeS004G030082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01AtanDown ^ 2) 1 q11EdgeS004G030082P01AtanP1 q11EdgeS004G030082P01AtanP2 q11EdgeS004G030082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc6878ae18645421 : q11EdgeS004G030082P01AtanP3 = N3.frac (941483653253193008515436898803533516143080901472096606627141216449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanP3_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP3 = N3.frac (941483653253193008515436898803533516143080901472096606627141216449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6878ae18645421
  have hBridge2 : q11EdgeS004G030082P01AtanP2 = N3.frac (96059839332824518911974778204793453284483201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59a5858f26f9ee84
  have hBridge3 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge10 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96059839332824518911974778204793453284483201 : Int) * (9801012158589770819649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (941483653253193008515436898803533516143080901472096606627141216449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01AtanP2 * (q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (941483653253193008515436898803533516143080901472096606627141216449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (941483653253193008515436898803533516143080901472096606627141216449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (941483653253193008515436898803533516143080901472096606627141216449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P01AtanP2 * (q11EdgeS004G030082P01AtanDown ^ 2)) = q11EdgeS004G030082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01AtanDown ^ 2) 2 q11EdgeS004G030082P01AtanP2 q11EdgeS004G030082P01AtanP3 q11EdgeS004G030082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a69a3e56046e9439 : q11EdgeS004G030082P01AtanP4 = N3.frac (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanP4_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP4 = N3.frac (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a69a3e56046e9439
  have hBridge2 : q11EdgeS004G030082P01AtanP3 = N3.frac (941483653253193008515436898803533516143080901472096606627141216449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6878ae18645421
  have hBridge3 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge10 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (941483653253193008515436898803533516143080901472096606627141216449 : Int) * (9801012158589770819649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01AtanP3 * (q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P01AtanP3 * (q11EdgeS004G030082P01AtanDown ^ 2)) = q11EdgeS004G030082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01AtanDown ^ 2) 3 q11EdgeS004G030082P01AtanP3 q11EdgeS004G030082P01AtanP4 q11EdgeS004G030082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87f7305f0f69a657 : q11EdgeS004G030082P01AtanP5 = N3.frac (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanP5_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP5 = N3.frac (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87f7305f0f69a657
  have hBridge2 : q11EdgeS004G030082P01AtanP4 = N3.frac (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a69a3e56046e9439
  have hBridge3 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge10 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9227492732648060514645665121813793101555523812138766735724470661592559187496797651206401 : Int) * (9801012158589770819649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01AtanP4 * (q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P01AtanP4 * (q11EdgeS004G030082P01AtanDown ^ 2)) = q11EdgeS004G030082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01AtanDown ^ 2) 4 q11EdgeS004G030082P01AtanP4 q11EdgeS004G030082P01AtanP5 q11EdgeS004G030082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9d32cef713bb5a38 : q11EdgeS004G030082P01AtanP6 = N3.frac (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanP6_exact : (q11EdgeS004G030082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P01AtanP6 = N3.frac (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d32cef713bb5a38
  have hBridge2 : q11EdgeS004G030082P01AtanP5 = N3.frac (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_87f7305f0f69a657
  have hBridge3 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99000061407 : Int) * (99000061407 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9801012158589770819649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P01AtanDown ^ 2) = (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanDown) := pow_two q11EdgeS004G030082P01AtanDown
  have hBridge10 : (q11EdgeS004G030082P01AtanDown ^ 2) = N3.frac (9801012158589770819649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90438768465982390591400938392866263888139109781888663935530127445839213470904812301229311391738055131445373249 : Int) * (9801012158589770819649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P01AtanP5 * (q11EdgeS004G030082P01AtanDown ^ 2)) = N3.frac (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P01AtanP5 * (q11EdgeS004G030082P01AtanDown ^ 2)) = q11EdgeS004G030082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P01AtanDown ^ 2) 5 q11EdgeS004G030082P01AtanP5 q11EdgeS004G030082P01AtanP6 q11EdgeS004G030082P01AtanP5_exact hBridge19
def q11EdgeS004G030082P01AtanSeries : QI := ⟨((118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669 : Rat) / (385 * 2 ^ 520)), ((118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS004G030082P01AtanShifted : QI := ⟨((69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989 : Rat) / (36716461181640625 * 2 ^ 520)), ((13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS004G030082P01AtanPositive : QI := ⟨((25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153 : Rat) / (7343292236328125 * 2 ^ 520)), ((128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS004G030082P01AtanValue : QI := ⟨((559294535793 : Rat) / 549755813888), ((279647267897 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f0d63e5c45c37f4a : q11EdgeS004G030082P01AtanSeries.lo = N3.frac (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f0772b42fae734b : q11EdgeS004G030082P01AtanSeries.hi = N3.frac (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanSeries_exact : atser q11EdgeS004G030082P01AtanRatio = q11EdgeS004G030082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P01AtanRatio q11EdgeS004G030082P01AtanDown q11EdgeS004G030082P01AtanUp q11EdgeS004G030082P01AtanH0 q11EdgeS004G030082P01AtanP6 q11EdgeS004G030082P01AtanSeries
    q11EdgeS004G030082P01AtanDown_exact q11EdgeS004G030082P01AtanUp_exact q11EdgeS004G030082P01AtanH0_exact q11EdgeS004G030082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P01AtanDown = N3.frac (99000061407) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P01AtanUp = N3.frac (3093751919) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G030082P01AtanH0 = N3.frac (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dadd4f400e10c60
  have hBridge7 : q11EdgeS004G030082P01AtanP6 = N3.frac (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d32cef713bb5a38
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99000061407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99000061407 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G030082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (99000061407 : Int) * (991492559386340589854407977742249364107219973726663446618342432764543496442734867225273023438084921618983861849900633873437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (98157824263831312632602990986113376264921479130996607848438167336243574920153237914322021022710957502760184180082167370318487266145859 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanH0) = N3.frac (98157824263831312632602990986113376264921479130996607848438167336243574920153237914322021022710957502760184180082167370318487266145859) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99000061407 : Int) * (886391469342978566206453976314182230122836256195335655859904578216478727098561468408457452660947087964379597027874649557131468169601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (87752809895595835998723758694823364307148994516344214117107172632591828522066780313801378371580557259251410734417504996854620703562564890688607 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) = N3.frac (87752809895595835998723758694823364307148994516344214117107172632591828522066780313801378371580557259251410734417504996854620703562564890688607) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (87752809895595835998723758694823364307148994516344214117107172632591828522066780313801378371580557259251410734417504996854620703562564890688607 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6750216145815064307594135284217181869780691885872631855162090202507063732466675408753952182429273635327031594955192692065740054120197299283739 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) / (13 : Rat)) = N3.frac (6750216145815064307594135284217181869780691885872631855162090202507063732466675408753952182429273635327031594955192692065740054120197299283739) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((98157824263831312632602990986113376264921479130996607848438167336243574920153237914322021022710957502760184180082167370318487266145859 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (6750216145815064307594135284217181869780691885872631855162090202507063732466675408753952182429273635327031594955192692065740054120197299283739 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanH0) - ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) / (13 : Rat))) = N3.frac (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((98157824263831312632602990986113376264921479130996607848438167336243574920153237914322021022710957502760184180082167370318487266145859 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (6750216145815064307594135284217181869780691885872631855162090202507063732466675408753952182429273635327031594955192692065740054120197299283739 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (118665528149743603053663253245543037619375143430820841486170873606589678122489917943430644100167791659472524259250806430782356864755207445177132820308508364699 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanH0) + ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) / (13 : Rat))) = N3.frac (118665528149743603053663253245543037619375143430820841486170873606589678122489917943430644100167791659472524259250806430782356864755207445177132820308508364699) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3093751919 : Int) * 1099511627776 - (99000061407 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G030082P01AtanUp - q11EdgeS004G030082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((118665528149743603053663253245543037619375143430820841486170873606589678122489917943430644100167791659472524259250806430782356864755207445177132820308508364699 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanH0) + ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P01AtanUp - q11EdgeS004G030082P01AtanDown)) = N3.frac (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G030082P01AtanSeries.lo = N3.frac (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d63e5c45c37f4a
  have hBridge52 : q11EdgeS004G030082P01AtanSeries.hi = N3.frac (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f0772b42fae734b
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanH0) - ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) / (13 : Rat))) = q11EdgeS004G030082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanH0) + ((q11EdgeS004G030082P01AtanDown * q11EdgeS004G030082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P01AtanUp - q11EdgeS004G030082P01AtanDown)) = q11EdgeS004G030082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_592bb20a5d2ffb2b : q11EdgeS004G030082P01AtanShifted.lo = N3.frac (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22e9579ba275bf6e : q11EdgeS004G030082P01AtanShifted.hi = N3.frac (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanShifted_exact : atanS q11EdgeS004G030082P01AtanReduced = q11EdgeS004G030082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P01AtanReduced q11EdgeS004G030082P01AtanRatio q11EdgeS004G030082P01AtanIndex q11EdgeS004G030082P01AtanSeries q11EdgeS004G030082P01AtanShifted
    q11EdgeS004G030082P01AtanIndex_exact q11EdgeS004G030082P01AtanRatio_exact q11EdgeS004G030082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P01AtanSeries.lo = N3.frac (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d63e5c45c37f4a
  have hBridge9 : q11EdgeS004G030082P01AtanSeries.hi = N3.frac (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f0772b42fae734b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (118665528149738405387230975646026190135206296200781110353418751680061203313033987504356644760103051116292053718551604616454241366382316825335460268388059885669 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G030082P01AtanSeries.lo) = N3.frac (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (118665528150945476245534910254624952552845512458534051771096887499670453551945686062876253863914109509151968668147339799264098414569954915813658810151430082459 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G030082P01AtanSeries.hi) = N3.frac (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P01AtanShifted.lo = N3.frac (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592bb20a5d2ffb2b
  have hBridge21 : q11EdgeS004G030082P01AtanShifted.hi = N3.frac (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e9579ba275bf6e
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G030082P01AtanSeries.lo) = q11EdgeS004G030082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G030082P01AtanSeries.hi) = q11EdgeS004G030082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c9393f8060b541e : q11EdgeS004G030082P01AtanPositive.lo = N3.frac (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17f55745bc086e8c : q11EdgeS004G030082P01AtanPositive.hi = N3.frac (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P01AtanPositive_exact : atanP q11EdgeS004G030082P01AtanMagnitude = q11EdgeS004G030082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P01AtanMagnitude q11EdgeS004G030082P01AtanReduced q11EdgeS004G030082P01AtanShifted q11EdgeS004G030082P01AtanPositive
    q11EdgeS004G030082P01AtanReduced_exact q11EdgeS004G030082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P01AtanMagnitude = N3.frac (4735551237328416675887) (2925888339275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt7 : (1 : Int) * 2925888339275000000000 < (4735551237328416675887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1809662898053416675886 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G030082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G030082P01AtanShifted.lo = N3.frac (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592bb20a5d2ffb2b
  have hBridge24 : q11EdgeS004G030082P01AtanShifted.hi = N3.frac (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e9579ba275bf6e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) - (13949653239617699875808153576959789401995183030668107407906582517010417679342996140749656110555333446656687506285821363148826338953586132348804801672416982334726783466914543 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P01AtanShifted.hi) = N3.frac (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (69748266197973384131350051316979932957797224036857219701352131972594161023761553124401354229208789732473433518327236738168163277778556676868312135836553557654094990213787989 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P01AtanShifted.lo) = N3.frac (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G030082P01AtanPositive.lo = N3.frac (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c9393f8060b541e
  have hBridge46 : q11EdgeS004G030082P01AtanPositive.hi = N3.frac (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17f55745bc086e8c
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G030082P01AtanShifted.hi) = q11EdgeS004G030082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G030082P01AtanShifted.lo) = q11EdgeS004G030082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G030082P01AtanValue_exact : atanI q11EdgeS004G030082P01AtanArgument = q11EdgeS004G030082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P01AtanArgument q11EdgeS004G030082P01AtanMagnitude q11EdgeS004G030082P01AtanPositive q11EdgeS004G030082P01AtanValue
    q11EdgeS004G030082P01AtanMagnitude_exact q11EdgeS004G030082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P01AtanArgument = N3.frac (4735551237328416675887) (2925888339275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2925888339275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925888339274999999999 rfl
  have hInt7 : (0 : Int) * 2925888339275000000000 ≤ (4735551237328416675887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4735551237328416675887 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P01AtanPositive.lo = N3.frac (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c9393f8060b541e
  have hBridge10 : q11EdgeS004G030082P01AtanPositive.hi = N3.frac (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17f55745bc086e8c
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1118589071586 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3347771554864075785677055134340930970009629044564633021591376344339877812571531210471073287088813230797693267546745020278022699762562485851420156267595517214368995609673728 rfl
  have hInt13 : (25642437321853235047222562026228925908995300411950570468824669323455594550032562239777875423974388521696606213368628370885753516533135398261628996581625657226785899835899153 : Int) * 1099511627776 < ((1118589071586 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21857336125936216613424505531231582502058514709966965857429967190000352419744462862130106423820648779264134200235467526492950175640755040659209506170599682785631004390326271 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P01AtanPositive.lo) = N3.frac (1118589071586) 1099511627776 := root129_rdn_cert (1118589071586 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1118589071588 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17283873433408839779065753971075486379031703967612092693303275698725190489771034161218862851003292714408120905130913068649990376691863776566065798602879191495727258477264895 rfl
  have hInt17 : (128212186609381290484433654390983650907132732192875482519105830823599190095091772366594809199247719961108064572717748482256281686349606289853131177318742578316234167861235371 : Int) * 1099511627776 ≤ (1118589071588 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108741664970592622216442049356787080981309014805045901701803441972975960671808936201787035703544017335901016433780149665204874000324723855987082513588096808504272741522735104 rfl
  have hBridge18 : (rup q11EdgeS004G030082P01AtanPositive.hi) = N3.frac (1118589071588) 1099511627776 := root129_rup_cert (1118589071588 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P01AtanValue.lo = N3.frac (559294535793) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G030082P01AtanValue.hi = N3.frac (279647267897) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1118589071586 : Int) * 549755813888 = (559294535793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P01AtanPositive.lo) = q11EdgeS004G030082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1118589071588 : Int) * 274877906944 = (279647267897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P01AtanPositive.hi) = q11EdgeS004G030082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P01 : EV := ⟨⟨((325319513243 : Rat) / 1099511627776), ((325319513253 : Rat) / 1099511627776)⟩, ⟨((624986399709 : Rat) / 1099511627776), ((1249972799427 : Rat) / 2199023255552)⟩, ⟨((559294535793 : Rat) / 549755813888), ((279647267897 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G030082P01AtU_exact : edge q11EdgeS004G030082P01U q11EdgeS004G030082Y = q11EdgeS004G030082P01 := by
  refine q11Edge082_exact q11EdgeS004G030082P01U q11EdgeS004G030082Y q11EdgeS004G030082P01LogArgument q11EdgeS004G030082P01AtanArgument q11EdgeS004G030082P01LogValue q11EdgeS004G030082P01AtanValue q11EdgeS004G030082P01
    q11EdgeS004G030082P01LogArgument_exact q11EdgeS004G030082P01AtanArgument_exact q11EdgeS004G030082P01LogValue_exact q11EdgeS004G030082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P01U = N3.frac (4735551237328416675887) (3152986981476739002500) := rfl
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
  have hInt18 : (0 : Int) * 3152986981476739002500 ≤ (4735551237328416675887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4735551237328416675887 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P01LogValue.lo = N3.frac (624986399709) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G030082P01LogValue.hi = N3.frac (1249972799427) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (624986399709 : Int) * (1099511627776 : Int) = (624986399709 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) = N3.frac (624986399709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1249972799427 : Int) * (2199023255552 : Int) = (1249972799427 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) = N3.frac (1249972799427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P01AtanValue.lo = N3.frac (559294535793) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G030082P01AtanValue.hi = N3.frac (279647267897) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((624986399709 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-474525228067 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) - (1 : Rat)) = N3.frac (-474525228067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4735551237328416675887 : Int) * (-474525228067 : Int) * (3466745848360026060919081533440000 : Int) = (-2247138530916230966905284694520429 : Int) * 3152986981476739002500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2247138530916230966905284694520429) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (559294535793 : Int) * (5416790388062540720186064896 : Int) = (5113854251553008797406484375 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.lo) = N3.frac (5113854251553008797406484375) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2247138530916230966905284694520429 : Int) * 5416790388062540720186064896 + (5113854251553008797406484375 : Int) * 3466745848360026060919081533440000) * (3466745848360026060919081533440000 : Int) = (1025728190077694663434865305479571 : Int) * 3466745848360026060919081533440000 * 5416790388062540720186064896 := rfl
  have hBridge57 : ((q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.lo)) = N3.frac (1025728190077694663434865305479571) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1249972799427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-949050456125 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) - (1 : Rat)) = N3.frac (-949050456125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3152986981476739002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55467933573760416974705304535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4735551237328416675887 : Int) * (-949050456125 : Int) * (55467933573760416974705304535040 : Int) = (-35954216494318735781396909111663 : Int) * 3152986981476739002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) - (1 : Rat))) = N3.frac (-35954216494318735781396909111663) (55467933573760416974705304535040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2708395194031270360093032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (279647267897 : Int) * (2708395194031270360093032448 : Int) = (2556927125781076099233359375 : Int) * 1261194792590695601 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.hi) = N3.frac (2556927125781076099233359375) (2708395194031270360093032448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55467933573760416974705304535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2708395194031270360093032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55467933573760416974705304535040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35954216494318735781396909111663 : Int) * 2708395194031270360093032448 + (2556927125781076099233359375 : Int) * 55467933573760416974705304535040) * (55467933573760416974705304535040 : Int) = (16411651041677702730902290888337 : Int) * 55467933573760416974705304535040 * 2708395194031270360093032448 := rfl
  have hBridge77 : ((q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.hi)) = N3.frac (16411651041677702730902290888337) (55467933573760416974705304535040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3466745848360026060919081533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (325319513243 : Int) * 3466745848360026060919081533440000 ≤ (1025728190077694663434865305479571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381623345786949709819775178244096 rfl
  have hInt80 : (1025728190077694663434865305479571 : Int) * 1099511627776 < ((325319513243 : Int)+1) * 3466745848360026060919081533440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085122502573076351099306355195903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.lo))) = N3.frac (325319513243) 1099511627776 := root129_rdn_cert (325319513243 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55467933573760416974705304535040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((325319513253 : Int)-1) * 55467933573760416974705304535040 < (16411651041677702730902290888337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16729258142930284361226945298431 rfl
  have hInt84 : (16411651041677702730902290888337 : Int) * 1099511627776 ≤ (325319513253 : Int) * 55467933573760416974705304535040 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38738675430830132613478359236608 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.hi))) = N3.frac (325319513253) 1099511627776 := root129_rup_cert (325319513253 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P01.g.lo = N3.frac (325319513243) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (325319513243 : Int) * 1099511627776 = (325319513243 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.lo))) = q11EdgeS004G030082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P01.g.hi = N3.frac (325319513253) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (325319513253 : Int) * 1099511627776 = (325319513253 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P01AtanValue.hi))) = q11EdgeS004G030082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P01.l.lo = N3.frac (624986399709) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (624986399709 : Int) * 1099511627776 = (624986399709 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.lo) = q11EdgeS004G030082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P01.l.hi = N3.frac (1249972799427) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1249972799427 : Int) * 2199023255552 = (1249972799427 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P01LogValue.hi) = q11EdgeS004G030082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P01.a.lo = N3.frac (559294535793) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (559294535793 : Int) * 549755813888 = (559294535793 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G030082P01AtanValue.lo = q11EdgeS004G030082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P01.a.hi = N3.frac (279647267897) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (279647267897 : Int) * 274877906944 = (279647267897 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G030082P01AtanValue.hi = q11EdgeS004G030082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P01_exact : edge (q11EdgeS004G030082X - pinnedEdge 1) q11EdgeS004G030082Y = q11EdgeS004G030082P01 := by
  rw [q11EdgeS004G030082P01U_exact]
  exact q11EdgeS004G030082P01AtU_exact

end Li2Lean.P0.Q11Data
end
