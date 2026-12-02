/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082P04U : Rat := ((7738609693853303513291 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082P04LogArgument : Rat := ((75713635561806824293200000745120763813650681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082P04AtanArgument : Rat := ((7738609693853303513291 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082P04U_exact : q11EdgeS004G014082X - pinnedEdge 4 = q11EdgeS004G014082P04U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (24 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (7738609693853303513291 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 4) = N3.frac (7738609693853303513291) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P04U = N3.frac (7738609693853303513291) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7738609693853303513291 : Int) * 5603632866192731045000 = (7738609693853303513291 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 4) = q11EdgeS004G014082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P04LogArgument_exact : q11EdgeS004G014082P04U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P04LogArgument := by
  have hBridge1 : q11EdgeS004G014082P04U = N3.frac (7738609693853303513291) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7738609693853303513291 : Int) * (7738609693853303513291 : Int) * (31400701299075361992158195195706792025000000 : Int) = (59886079993800319927777500745120763813650681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082P04U * q11EdgeS004G014082P04U) = N3.frac (59886079993800319927777500745120763813650681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04U ^ 2) = (q11EdgeS004G014082P04U * q11EdgeS004G014082P04U) := pow_two q11EdgeS004G014082P04U
  have hBridge8 : (q11EdgeS004G014082P04U ^ 2) = N3.frac (59886079993800319927777500745120763813650681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((59886079993800319927777500745120763813650681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (75713635561806824293200000745120763813650681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P04U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (75713635561806824293200000745120763813650681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P04LogArgument = N3.frac (75713635561806824293200000745120763813650681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75713635561806824293200000745120763813650681 : Int) * 31400701299075361992158195195706792025000000 = (75713635561806824293200000745120763813650681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P04U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P04AtanArgument_exact : q11EdgeS004G014082P04U / q11EdgeS004G014082Y = q11EdgeS004G014082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P04U = N3.frac (7738609693853303513291) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7738609693853303513291 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (7738609693853303513291 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P04U / q11EdgeS004G014082Y) = N3.frac (7738609693853303513291) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P04AtanArgument = N3.frac (7738609693853303513291) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7738609693853303513291 : Int) * 3978386050650000000000 = (7738609693853303513291 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P04U / q11EdgeS004G014082Y) = q11EdgeS004G014082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P04LogK : Int := 1
def q11EdgeS004G014082P04LogDown : Rat := ((662787925407 : Rat) / 549755813888)
def q11EdgeS004G014082P04LogUp : Rat := ((1325575850815 : Rat) / 1099511627776)
def q11EdgeS004G014082P04LogY : Rat := ((113032111519 : Rat) / 1212543739295)
theorem q11EdgeS004G014082P04LogK_exact : logRed q11EdgeS004G014082P04LogArgument = q11EdgeS004G014082P04LogK := by
  have hBridge1 : q11EdgeS004G014082P04LogArgument = N3.frac (75713635561806824293200000745120763813650681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14852411664784683462223731885088333042339721 : Int) * 75713635561806824293200000745120763813650681 + (-35812260155939558095927210711263168320597713 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P04LogArgument.num = (75713635561806824293200000745120763813650681 : Int) ∧ q11EdgeS004G014082P04LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (14852411664784683462223731885088333042339721) (-35812260155939558095927210711263168320597713) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75713635561806824293200000745120763813650681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75713635561806824293200000745120763813650681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75713635561806824293200000745120763813650681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62801402598150723984316390391413584050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75713635561806824293200000745120763813650681 : Int) * 1 * (62801402598150723984316390391413584050000000 : Int) = (75713635561806824293200000745120763813650681 : Int) * 31400701299075361992158195195706792025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P04LogArgument / pow2z (1 : Int)) = N3.frac (75713635561806824293200000745120763813650681) (62801402598150723984316390391413584050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (62801402598150723984316390391413584050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62801402598150723984316390391413584049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (75713635561806824293200000745120763813650681 : Int) * 3 ≤ (4 : Int) * 62801402598150723984316390391413584050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24064703707182423057665559330292044759047957 rfl
  have hBridge42 : (q11EdgeS004G014082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (62801402598150723984316390391413584050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62801402598150723984316390391413584049999999 rfl
  have hInt45 : (2 : Int) * 62801402598150723984316390391413584050000000 ≤ (75713635561806824293200000745120763813650681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101538101489119024910967221452535123340952043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75713635561806824293200000745120763813650681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G014082P04LogDown_exact : rdn (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK) = q11EdgeS004G014082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogArgument = N3.frac (75713635561806824293200000745120763813650681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62801402598150723984316390391413584050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75713635561806824293200000745120763813650681 : Int) * 1 * (62801402598150723984316390391413584050000000 : Int) = (75713635561806824293200000745120763813650681 : Int) * 31400701299075361992158195195706792025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK) = N3.frac (75713635561806824293200000745120763813650681) (62801402598150723984316390391413584050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62801402598150723984316390391413584050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1325575850814 : Int) * 62801402598150723984316390391413584050000000 ≤ (75713635561806824293200000745120763813650681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44865545761278321928707753207647878660915456 rfl
  have hInt18 : (75713635561806824293200000745120763813650681 : Int) * 1099511627776 < ((1325575850814 : Int)+1) * 62801402598150723984316390391413584050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17935856836872402055608637183765705389084543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK)) = N3.frac (1325575850814) 1099511627776 := root129_rdn_cert (1325575850814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P04LogDown = N3.frac (662787925407) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1325575850814 : Int) * 549755813888 = (662787925407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK)) = q11EdgeS004G014082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P04LogUp_exact : rup (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK) = q11EdgeS004G014082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogArgument = N3.frac (75713635561806824293200000745120763813650681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62801402598150723984316390391413584050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75713635561806824293200000745120763813650681 : Int) * 1 * (62801402598150723984316390391413584050000000 : Int) = (75713635561806824293200000745120763813650681 : Int) * 31400701299075361992158195195706792025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK) = N3.frac (75713635561806824293200000745120763813650681) (62801402598150723984316390391413584050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62801402598150723984316390391413584050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1325575850815 : Int)-1) * 62801402598150723984316390391413584050000000 < (75713635561806824293200000745120763813650681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44865545761278321928707753207647878660915455 rfl
  have hInt18 : (75713635561806824293200000745120763813650681 : Int) * 1099511627776 ≤ (1325575850815 : Int) * 62801402598150723984316390391413584050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17935856836872402055608637183765705389084544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK)) = N3.frac (1325575850815) 1099511627776 := root129_rup_cert (1325575850815 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P04LogUp = N3.frac (1325575850815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1325575850815 : Int) * 1099511627776 = (1325575850815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P04LogArgument / pow2z q11EdgeS004G014082P04LogK)) = q11EdgeS004G014082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P04LogY_exact : logCoordinate q11EdgeS004G014082P04LogDown = q11EdgeS004G014082P04LogY := by
  have hBridge1 : q11EdgeS004G014082P04LogDown = N3.frac (662787925407) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((662787925407 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (113032111519 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P04LogDown - (1 : Rat)) = N3.frac (113032111519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((662787925407 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1212543739295 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P04LogDown + (1 : Rat)) = N3.frac (1212543739295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113032111519 : Int) * 549755813888 * (1212543739295 : Int) = (113032111519 : Int) * 549755813888 * (1212543739295 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P04LogDown - (1 : Rat)) / (q11EdgeS004G014082P04LogDown + (1 : Rat))) = N3.frac (113032111519) (1212543739295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P04LogDown = ((q11EdgeS004G014082P04LogDown - (1 : Rat)) / (q11EdgeS004G014082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P04LogDown = N3.frac (113032111519) (1212543739295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt23 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113032111519 : Int) * 1212543739295 = (113032111519 : Int) * 1212543739295 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P04LogDown = q11EdgeS004G014082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P04LogH0 : Rat := ((682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484 : Rat) / 680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875)
def q11EdgeS004G014082P04LogH1 : Rat := ((155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769 : Rat) / 462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875)
def q11EdgeS004G014082P04LogH2 : Rat := ((63322089241309707182588242993336336913130967825938965938665380316749244704 : Rat) / 314644160498501838636156909500889349488275171952612571280618377231207171875)
def q11EdgeS004G014082P04LogH3 : Rat := ((30780306283192780362253063026346160297103608083289 : Rat) / 214005457585252037477476180959404044705482621211875)
def q11EdgeS004G014082P04LogH4 : Rat := ((16287871840848503070453524 : Rat) / 145555969650646591782605475)
def q11EdgeS004G014082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P04LogP1 : Rat := ((12776258234443652487361 : Rat) / 1470262319703500927097025)
def q11EdgeS004G014082P04LogP2 : Rat := ((163232774473189236245557941890489602264744321 : Rat) / 2161671288739919570479557383428323683893763850625)
def q11EdgeS004G014082P04LogP3 : Rat := ((2085504078994167618236348452069254945133288289795850510848349026881 : Rat) / 3178223843419210491274312217180700499881567393460733043238569466981890625)
def q11EdgeS004G014082P04LogP4 : Rat := ((26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041 : Rat) / 4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625)
def q11EdgeS004G014082P04LogP5 : Rat := ((340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801 : Rat) / 6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625)
def q11EdgeS004G014082P04LogP6 : Rat := ((4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161 : Rat) / 10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625)
theorem q11EdgeS004G014082P04LogH6_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 6 0 = q11EdgeS004G014082P04LogH6 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P04LogH5_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 5 1 = q11EdgeS004G014082P04LogH5 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12776258234443652487361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1470262319703500927097025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH6)) = q11EdgeS004G014082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 5 0 q11EdgeS004G014082P04LogH6 q11EdgeS004G014082P04LogH5 q11EdgeS004G014082P04LogH6_exact hBridge32
theorem q11EdgeS004G014082P04LogH4_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 4 2 = q11EdgeS004G014082P04LogH4 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH4 = N3.frac (16287871840848503070453524) (145555969650646591782605475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16172885516738510198067275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12776258234443652487361 : Int) * (1 : Int) * (16172885516738510198067275 : Int) = (12776258234443652487361 : Int) * 1470262319703500927097025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH5) = N3.frac (12776258234443652487361) (16172885516738510198067275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16172885516738510198067275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145555969650646591782605475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16172885516738510198067275 + (12776258234443652487361 : Int) * 9) * (145555969650646591782605475 : Int) = (16287871840848503070453524 : Int) * 9 * 16172885516738510198067275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH5)) = N3.frac (16287871840848503070453524) (145555969650646591782605475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145555969650646591782605475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145555969650646591782605475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16287871840848503070453524 : Int) * 145555969650646591782605475 = (16287871840848503070453524 : Int) * 145555969650646591782605475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH5)) = q11EdgeS004G014082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 4 1 q11EdgeS004G014082P04LogH5 q11EdgeS004G014082P04LogH4 q11EdgeS004G014082P04LogH5_exact hBridge32
theorem q11EdgeS004G014082P04LogH3_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 3 3 = q11EdgeS004G014082P04LogH3 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH3 = N3.frac (30780306283192780362253063026346160297103608083289) (214005457585252037477476180959404044705482621211875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P04LogH4 = N3.frac (16287871840848503070453524) (145555969650646591782605475) := rfl
  have hInt19 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145555969650646591782605475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214005457585252037477476180959404044705482621211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12776258234443652487361 : Int) * (16287871840848503070453524 : Int) * (214005457585252037477476180959404044705482621211875 : Int) = (208098056728203579756465746431296767748947910164 : Int) * 1470262319703500927097025 * 145555969650646591782605475 := rfl
  have hBridge23 : ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH4) = N3.frac (208098056728203579756465746431296767748947910164) (214005457585252037477476180959404044705482621211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214005457585252037477476180959404044705482621211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214005457585252037477476180959404044705482621211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214005457585252037477476180959404044705482621211875 + (208098056728203579756465746431296767748947910164 : Int) * 7) * (214005457585252037477476180959404044705482621211875 : Int) = (30780306283192780362253063026346160297103608083289 : Int) * 7 * 214005457585252037477476180959404044705482621211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH4)) = N3.frac (30780306283192780362253063026346160297103608083289) (214005457585252037477476180959404044705482621211875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214005457585252037477476180959404044705482621211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214005457585252037477476180959404044705482621211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30780306283192780362253063026346160297103608083289 : Int) * 214005457585252037477476180959404044705482621211875 = (30780306283192780362253063026346160297103608083289 : Int) * 214005457585252037477476180959404044705482621211875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH4)) = q11EdgeS004G014082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 3 2 q11EdgeS004G014082P04LogH4 q11EdgeS004G014082P04LogH3 q11EdgeS004G014082P04LogH4_exact hBridge32
theorem q11EdgeS004G014082P04LogH2_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 2 4 = q11EdgeS004G014082P04LogH2 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH2 = N3.frac (63322089241309707182588242993336336913130967825938965938665380316749244704) (314644160498501838636156909500889349488275171952612571280618377231207171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P04LogH3 = N3.frac (30780306283192780362253063026346160297103608083289) (214005457585252037477476180959404044705482621211875) := rfl
  have hInt19 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214005457585252037477476180959404044705482621211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12776258234443652487361 : Int) * (30780306283192780362253063026346160297103608083289 : Int) * (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) = (393257141609339455356861093158467015475933435416451682541704870507810329 : Int) * 1470262319703500927097025 * 214005457585252037477476180959404044705482621211875 := rfl
  have hBridge23 : ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH3) = N3.frac (393257141609339455356861093158467015475933435416451682541704870507810329) (314644160498501838636156909500889349488275171952612571280618377231207171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 314644160498501838636156909500889349488275171952612571280618377231207171875 + (393257141609339455356861093158467015475933435416451682541704870507810329 : Int) * 5) * (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) = (63322089241309707182588242993336336913130967825938965938665380316749244704 : Int) * 5 * 314644160498501838636156909500889349488275171952612571280618377231207171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH3)) = N3.frac (63322089241309707182588242993336336913130967825938965938665380316749244704) (314644160498501838636156909500889349488275171952612571280618377231207171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63322089241309707182588242993336336913130967825938965938665380316749244704 : Int) * 314644160498501838636156909500889349488275171952612571280618377231207171875 = (63322089241309707182588242993336336913130967825938965938665380316749244704 : Int) * 314644160498501838636156909500889349488275171952612571280618377231207171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH3)) = q11EdgeS004G014082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 2 3 q11EdgeS004G014082P04LogH3 q11EdgeS004G014082P04LogH2 q11EdgeS004G014082P04LogH3_exact hBridge32
theorem q11EdgeS004G014082P04LogH1_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 1 5 = q11EdgeS004G014082P04LogH1 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH1 = N3.frac (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769) (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P04LogH2 = N3.frac (63322089241309707182588242993336336913130967825938965938665380316749244704) (314644160498501838636156909500889349488275171952612571280618377231207171875) := rfl
  have hInt19 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314644160498501838636156909500889349488275171952612571280618377231207171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12776258234443652487361 : Int) * (63322089241309707182588242993336336913130967825938965938665380316749244704 : Int) * (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) = (809019364091458961732474249920116023011656016426116666813654188976670217904945745198647656186144 : Int) * 1470262319703500927097025 * 314644160498501838636156909500889349488275171952612571280618377231207171875 := rfl
  have hBridge23 : ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH2) = N3.frac (809019364091458961732474249920116023011656016426116666813654188976670217904945745198647656186144) (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 + (809019364091458961732474249920116023011656016426116666813654188976670217904945745198647656186144 : Int) * 3) * (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) = (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769 : Int) * 3 * 462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH2)) = N3.frac (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769) (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769 : Int) * 462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 = (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769 : Int) * 462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH2)) = q11EdgeS004G014082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 1 4 q11EdgeS004G014082P04LogH2 q11EdgeS004G014082P04LogH1 q11EdgeS004G014082P04LogH2_exact hBridge32
theorem q11EdgeS004G014082P04LogH0_exact : hsum (q11EdgeS004G014082P04LogY ^ 2) 0 6 = q11EdgeS004G014082P04LogH0 := by
  have hBridge1 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt2 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge6 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge8 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P04LogH0 = N3.frac (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484) (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P04LogH1 = N3.frac (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769) (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875) := rfl
  have hInt19 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12776258234443652487361 : Int) * (155012170462654114933506151008172999351690591502734205131294326718457435529325284051521548981576769 : Int) * (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) = (1980475519312467760410174156555869663279082810509715693162793593753131948090097750849231528331829908121734075930623716609 : Int) * 1470262319703500927097025 * 462609453295687967915321030274758649986036806458924265393442017588442295934261014918968703976171875 := rfl
  have hBridge23 : ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH1) = N3.frac (1980475519312467760410174156555869663279082810509715693162793593753131948090097750849231528331829908121734075930623716609) (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 + (1980475519312467760410174156555869663279082810509715693162793593753131948090097750849231528331829908121734075930623716609 : Int) * 1) * (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) = (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484 : Int) * 1 * 680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH1)) = N3.frac (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484) (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484 : Int) * 680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 = (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484 : Int) * 680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P04LogY ^ 2) * q11EdgeS004G014082P04LogH1)) = q11EdgeS004G014082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 0 5 q11EdgeS004G014082P04LogH1 q11EdgeS004G014082P04LogH0 q11EdgeS004G014082P04LogH1_exact hBridge32
theorem q11EdgeS004G014082P04LogP0_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P04LogP0 := by
  have hBridge1 : q11EdgeS004G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P04LogP1_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P04LogP1 := by
  have hBridge1 : q11EdgeS004G014082P04LogP1 = N3.frac (12776258234443652487361) (1470262319703500927097025) := rfl
  have hBridge2 : q11EdgeS004G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt4 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge8 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge10 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12776258234443652487361 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1 * 1470262319703500927097025 := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogP0 * (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12776258234443652487361 : Int) * 1470262319703500927097025 = (12776258234443652487361 : Int) * 1470262319703500927097025 := rfl
  have hBridge19 : (q11EdgeS004G014082P04LogP0 * (q11EdgeS004G014082P04LogY ^ 2)) = q11EdgeS004G014082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 0 q11EdgeS004G014082P04LogP0 q11EdgeS004G014082P04LogP1 q11EdgeS004G014082P04LogP0_exact hBridge19
theorem q11EdgeS004G014082P04LogP2_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P04LogP2 := by
  have hBridge1 : q11EdgeS004G014082P04LogP2 = N3.frac (163232774473189236245557941890489602264744321) (2161671288739919570479557383428323683893763850625) := rfl
  have hBridge2 : q11EdgeS004G014082P04LogP1 = N3.frac (12776258234443652487361) (1470262319703500927097025) := rfl
  have hBridge3 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt4 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge8 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge10 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge9.trans hBridge8
  have hInt11 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2161671288739919570479557383428323683893763850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12776258234443652487361 : Int) * (12776258234443652487361 : Int) * (2161671288739919570479557383428323683893763850625 : Int) = (163232774473189236245557941890489602264744321 : Int) * 1470262319703500927097025 * 1470262319703500927097025 := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogP1 * (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (163232774473189236245557941890489602264744321) (2161671288739919570479557383428323683893763850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2161671288739919570479557383428323683893763850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2161671288739919570479557383428323683893763850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163232774473189236245557941890489602264744321 : Int) * 2161671288739919570479557383428323683893763850625 = (163232774473189236245557941890489602264744321 : Int) * 2161671288739919570479557383428323683893763850625 := rfl
  have hBridge19 : (q11EdgeS004G014082P04LogP1 * (q11EdgeS004G014082P04LogY ^ 2)) = q11EdgeS004G014082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 1 q11EdgeS004G014082P04LogP1 q11EdgeS004G014082P04LogP2 q11EdgeS004G014082P04LogP1_exact hBridge19
theorem q11EdgeS004G014082P04LogP3_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P04LogP3 := by
  have hBridge1 : q11EdgeS004G014082P04LogP3 = N3.frac (2085504078994167618236348452069254945133288289795850510848349026881) (3178223843419210491274312217180700499881567393460733043238569466981890625) := rfl
  have hBridge2 : q11EdgeS004G014082P04LogP2 = N3.frac (163232774473189236245557941890489602264744321) (2161671288739919570479557383428323683893763850625) := rfl
  have hBridge3 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt4 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge8 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge10 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge9.trans hBridge8
  have hInt11 : (2161671288739919570479557383428323683893763850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3178223843419210491274312217180700499881567393460733043238569466981890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163232774473189236245557941890489602264744321 : Int) * (12776258234443652487361 : Int) * (3178223843419210491274312217180700499881567393460733043238569466981890625 : Int) = (2085504078994167618236348452069254945133288289795850510848349026881 : Int) * 2161671288739919570479557383428323683893763850625 * 1470262319703500927097025 := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogP2 * (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (2085504078994167618236348452069254945133288289795850510848349026881) (3178223843419210491274312217180700499881567393460733043238569466981890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3178223843419210491274312217180700499881567393460733043238569466981890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3178223843419210491274312217180700499881567393460733043238569466981890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2085504078994167618236348452069254945133288289795850510848349026881 : Int) * 3178223843419210491274312217180700499881567393460733043238569466981890625 = (2085504078994167618236348452069254945133288289795850510848349026881 : Int) * 3178223843419210491274312217180700499881567393460733043238569466981890625 := rfl
  have hBridge19 : (q11EdgeS004G014082P04LogP2 * (q11EdgeS004G014082P04LogY ^ 2)) = q11EdgeS004G014082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 2 q11EdgeS004G014082P04LogP2 q11EdgeS004G014082P04LogP3 q11EdgeS004G014082P04LogP2_exact hBridge19
theorem q11EdgeS004G014082P04LogP4_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P04LogP4 := by
  have hBridge1 : q11EdgeS004G014082P04LogP4 = N3.frac (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041) (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625) := rfl
  have hBridge2 : q11EdgeS004G014082P04LogP3 = N3.frac (2085504078994167618236348452069254945133288289795850510848349026881) (3178223843419210491274312217180700499881567393460733043238569466981890625) := rfl
  have hBridge3 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt4 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge8 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge10 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge9.trans hBridge8
  have hInt11 : (3178223843419210491274312217180700499881567393460733043238569466981890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2085504078994167618236348452069254945133288289795850510848349026881 : Int) * (12776258234443652487361 : Int) * (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 : Int) = (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041 : Int) * 3178223843419210491274312217180700499881567393460733043238569466981890625 * 1470262319703500927097025 := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogP3 * (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041) (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041 : Int) * 4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 = (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041 : Int) * 4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 := rfl
  have hBridge19 : (q11EdgeS004G014082P04LogP3 * (q11EdgeS004G014082P04LogY ^ 2)) = q11EdgeS004G014082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 3 q11EdgeS004G014082P04LogP3 q11EdgeS004G014082P04LogP4 q11EdgeS004G014082P04LogP3_exact hBridge19
theorem q11EdgeS004G014082P04LogP5_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P04LogP5 := by
  have hBridge1 : q11EdgeS004G014082P04LogP5 = N3.frac (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801) (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625) := rfl
  have hBridge2 : q11EdgeS004G014082P04LogP4 = N3.frac (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041) (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625) := rfl
  have hBridge3 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt4 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge8 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge10 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge9.trans hBridge8
  have hInt11 : (4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26644938662215059542515589363685289885746839783842446199708348454028656148190039501751041 : Int) * (12776258234443652487361 : Int) * (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 : Int) = (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801 : Int) * 4672822760562504726417384144189481312990270772312366317105474925135780767012737524434027312890625 * 1470262319703500927097025 := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogP4 * (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801) (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801 : Int) * 6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 = (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801 : Int) * 6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 := rfl
  have hBridge19 : (q11EdgeS004G014082P04LogP4 * (q11EdgeS004G014082P04LogY ^ 2)) = q11EdgeS004G014082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 4 q11EdgeS004G014082P04LogP4 q11EdgeS004G014082P04LogP5 q11EdgeS004G014082P04LogP4_exact hBridge19
theorem q11EdgeS004G014082P04LogP6_exact : (q11EdgeS004G014082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P04LogP6 := by
  have hBridge1 : q11EdgeS004G014082P04LogP6 = N3.frac (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161) (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625) := rfl
  have hBridge2 : q11EdgeS004G014082P04LogP5 = N3.frac (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801) (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625) := rfl
  have hBridge3 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hInt4 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge8 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge10 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge9.trans hBridge8
  have hInt11 : (6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (340422616989371192471938058633096765439767835131213754388972648168956219129654848642348691437398288454621092801 : Int) * (12776258234443652487361 : Int) * (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 : Int) = (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161 : Int) * 6870275231507945087726685518569945326077288794065717748460621590357369328909182250286223157726343129129460237142587890625 * 1470262319703500927097025 := rfl
  have hBridge15 : (q11EdgeS004G014082P04LogP5 * (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161) (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161 : Int) * 10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 = (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161 : Int) * 10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 := rfl
  have hBridge19 : (q11EdgeS004G014082P04LogP5 * (q11EdgeS004G014082P04LogY ^ 2)) = q11EdgeS004G014082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04LogY ^ 2) 5 q11EdgeS004G014082P04LogP5 q11EdgeS004G014082P04LogP6 q11EdgeS004G014082P04LogP5_exact hBridge19
def q11EdgeS004G014082P04LogPositive : QI := ⟨((967711017763 : Rat) / 1099511627776), ((967711017765 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P04LogPositive_exact : logPos q11EdgeS004G014082P04LogArgument q11EdgeS004G014082P04LogK = q11EdgeS004G014082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P04LogArgument q11EdgeS004G014082P04LogK q11EdgeS004G014082P04LogDown q11EdgeS004G014082P04LogUp q11EdgeS004G014082P04LogY q11EdgeS004G014082P04LogH0 q11EdgeS004G014082P04LogP6 q11EdgeS004G014082P04LogPositive
    q11EdgeS004G014082P04LogDown_exact q11EdgeS004G014082P04LogUp_exact q11EdgeS004G014082P04LogY_exact q11EdgeS004G014082P04LogH0_exact q11EdgeS004G014082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P04LogDown = N3.frac (662787925407) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G014082P04LogUp = N3.frac (1325575850815) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P04LogY = N3.frac (113032111519) (1212543739295) := rfl
  have hBridge7 : q11EdgeS004G014082P04LogH0 = N3.frac (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484) (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875) := rfl
  have hBridge8 : q11EdgeS004G014082P04LogP6 = N3.frac (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161) (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (662787925407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662787925406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1212543739295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212543739294 rfl
  have hInt15 : (0 : Int) * 1212543739295 ≤ (113032111519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113032111519 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113032111519 : Int) * (682137723438599031445352040494980456944930673423015772790764331039132695510099140529185324143239799691938297553046824888484 : Int) * (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) = (77103467227028505871456419595442834969124981920074088291381639719262679991936596643040928232776844168738391494282993529023988226847196 : Int) * 1212543739295 * 680157247919286563684941866338424587281651590612506057097601537445379563562009042778336092614907969783816563477116201171875 := rfl
  have hBridge21 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0) = N3.frac (77103467227028505871456419595442834969124981920074088291381639719262679991936596643040928232776844168738391494282993529023988226847196) (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (77103467227028505871456419595442834969124981920074088291381639719262679991936596643040928232776844168738391494282993529023988226847196 : Int) * (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) = (154206934454057011742912839190885669938249963840148176582763279438525359983873193286081856465553688337476782988565987058047976453694392 : Int) * 1 * 824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) = N3.frac (154206934454057011742912839190885669938249963840148176582763279438525359983873193286081856465553688337476782988565987058047976453694392) (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12248033808930136222293196374065200639899406286813259894479856508876136835913456249362314444720556904065074391788796544006403951908282345086107091527099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113032111519 : Int) * (4349327263501311329083272982388571332273495274309080781008490576915054963910313622344812734233777149243145105340191190029939660588161 : Int) * (12248033808930136222293196374065200639899406286813259894479856508876136835913456249362314444720556904065074391788796544006403951908282345086107091527099609375 : Int) = (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * 1212543739295 * 10101106798878378206383262520134243335909719709269714500785765659826920244618503429672862244655953431046967065020605627674867151117421699462890625 := rfl
  have hBridge31 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) = N3.frac (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559) (12248033808930136222293196374065200639899406286813259894479856508876136835913456249362314444720556904065074391788796544006403951908282345086107091527099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1212543739295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (113032111519 : Int) * (113032111519 : Int) * (1470262319703500927097025 : Int) = (12776258234443652487361 : Int) * 1212543739295 * 1212543739295 := rfl
  have hBridge36 : (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) = N3.frac (12776258234443652487361) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082P04LogY ^ 2) = (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogY) := pow_two q11EdgeS004G014082P04LogY
  have hBridge38 : (q11EdgeS004G014082P04LogY ^ 2) = N3.frac (12776258234443652487361) (1470262319703500927097025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1470262319703500927097025 - (12776258234443652487361 : Int) * 1) * (1470262319703500927097025 : Int) = (1457486061469057274609664 : Int) * 1 * 1470262319703500927097025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2)) = N3.frac (1457486061469057274609664) (1470262319703500927097025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (12248033808930136222293196374065200639899406286813259894479856508876136835913456249362314444720556904065074391788796544006403951908282345086107091527099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1470262319703500927097025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12141601071921243064944858997040426097553430347776446015551908757290151795091544973014596248900359646485619690824299494727975763446356391285175091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1457486061469057274609664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * 1470262319703500927097025 * (12141601071921243064944858997040426097553430347776446015551908757290151795091544973014596248900359646485619690824299494727975763446356391285175091200000000000 : Int) = (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * 12248033808930136222293196374065200639899406286813259894479856508876136835913456249362314444720556904065074391788796544006403951908282345086107091527099609375 * (1457486061469057274609664 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))) = N3.frac (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559) (12141601071921243064944858997040426097553430347776446015551908757290151795091544973014596248900359646485619690824299494727975763446356391285175091200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12141601071921243064944858997040426097553430347776446015551908757290151795091544973014596248900359646485619690824299494727975763446356391285175091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * (6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 : Int) = (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * 1 * 12141601071921243064944858997040426097553430347776446015551908757290151795091544973014596248900359646485619690824299494727975763446356391285175091200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2)))) = N3.frac (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559) (6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G014082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G014082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G014082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1325575850815 : Int) * 549755813888 - (662787925407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G014082P04LogUp - q11EdgeS004G014082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1325575850814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (662787925407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1325575850814 : Int) = (1 : Int) * 1099511627776 * (662787925407 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082P04LogUp - q11EdgeS004G014082P04LogDown) / q11EdgeS004G014082P04LogDown) = N3.frac (1) (1325575850814) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (66778805895566836857196724483722343536543866912770453085535498165095834873003497351580279368951978055670908299533647221003866698954960152068463001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((154206934454057011742912839190885669938249963840148176582763279438525359983873193286081856465553688337476782988565987058047976453694392 : Int) * 6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 - (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * 824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125) * (66778805895566836857196724483722343536543866912770453085535498165095834873003497351580279368951978055670908299533647221003866698954960152068463001600000000000 : Int) = (12486358752697960245220681959160891610590969833111828523030465367058147563233573264104536478302459621553636080836675272370359330966963623500121818703471485867 : Int) * 824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 * 6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) = N3.frac (12486358752697960245220681959160891610590969833111828523030465367058147563233573264104536478302459621553636080836675272370359330966963623500121818703471485867) (66778805895566836857196724483722343536543866912770453085535498165095834873003497351580279368951978055670908299533647221003866698954960152068463001600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (66778805895566836857196724483722343536543866912770453085535498165095834873003497351580279368951978055670908299533647221003866698954960152068463001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12486358752697960245220681959160891610590969833111828523030465367058147563233573264104536478302459621553636080836675272370359330966963623500121818703471485867 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 66778805895566836857196724483722343536543866912770453085535498165095834873003497351580279368951978055670908299533647221003866698954960152068463001600000000000) * (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 : Int) = (573963865042675457460914164969696969435687357045707028045474752068017156468685826083122635655834593080341074532166591387029567504014018750180719414977811151030552403 : Int) * 66778805895566836857196724483722343536543866912770453085535498165095834873003497351580279368951978055670908299533647221003866698954960152068463001600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogK : Rat) * L2.lo)) = N3.frac (573963865042675457460914164969696969435687357045707028045474752068017156468685826083122635655834593080341074532166591387029567504014018750180719414977811151030552403) (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((154206934454057011742912839190885669938249963840148176582763279438525359983873193286081856465553688337476782988565987058047976453694392 : Int) * 6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 + (491613644280707320551678619782864717820624121653623514513331324175723139670725089675143723247083607749845083993111493024245460664442023283126559 : Int) * 824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125) * (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 : Int) = (2497271750541755149078971504042605708045238571380776450741369016875488170473087834635458486055062556693014384041434372843641556762699404726947908643140054033 : Int) * 824720412700648088279190564894689439001860919024672613863962542989961497822053574333047261557539944143965808654899205732170773486328125 * 6070800535960621532472429498520213048776715173888223007775954378645075897545772486507298124450179823242809845412149747363987881723178195642587545600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) = N3.frac (2497271750541755149078971504042605708045238571380776450741369016875488170473087834635458486055062556693014384041434372843641556762699404726947908643140054033) (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1325575850814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2497271750541755149078971504042605708045238571380776450741369016875488170473087834635458486055062556693014384041434372843641556762699404726947908643140054033 : Int) * 1325575850814 + (1 : Int) * 13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000) * (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 : Int) = (2497271750551830590005955771639872323209183693015164588072146540341877661147181000685435077214018199005297383742232950234333072037497055805236415523140054033 : Int) * 13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 * 1325575850814 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogUp - q11EdgeS004G014082P04LogDown) / q11EdgeS004G014082P04LogDown)) = N3.frac (2497271750551830590005955771639872323209183693015164588072146540341877661147181000685435077214018199005297383742232950234333072037497055805236415523140054033) (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2497271750551830590005955771639872323209183693015164588072146540341877661147181000685435077214018199005297383742232950234333072037497055805236415523140054033 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000) * (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 : Int) = (573963865043273042469467638650693422973891901542266762038314705208290703300598592074213795251934542990735909661497074364148482909483308816070017516649527405425752237 : Int) * 13355761179113367371439344896744468707308773382554090617107099633019166974600699470316055873790395611134181659906729444200773339790992030413692600320000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogUp - q11EdgeS004G014082P04LogDown) / q11EdgeS004G014082P04LogDown)) + ((q11EdgeS004G014082P04LogK : Rat) * L2.hi)) = N3.frac (573963865043273042469467638650693422973891901542266762038314705208290703300598592074213795251934542990735909661497074364148482909483308816070017516649527405425752237) (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (967711017763 : Int) * 652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 ≤ (573963865042675457460914164969696969435687357045707028045474752068017156468685826083122635655834593080341074532166591387029567504014018750180719414977811151030552403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598269055454488543424951342800102715233833153553925435979341686696805893777126312068011502258661113389826856034040268411684032675978709329796981591126852530998345728 rfl
  have hInt114 : (573963865042675457460914164969696969435687357045707028045474752068017156468685826083122635655834593080341074532166591387029567504014018750180719414977811151030552403 : Int) * 1099511627776 < ((967711017763 : Int)+1) * 652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53867720869406347758610419736248295865228046766098519934090912571708118654548466756014663453760547310084357828593005230931853056003323405246602408873147469001654271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogK : Rat) * L2.lo))) = N3.frac (967711017763) 1099511627776 := root129_rdn_cert (967711017763 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((967711017765 : Int)-1) * 652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 < (573963865043273042469467638650693422973891901542266762038314705208290703300598592074213795251934542990735909661497074364148482909483308816070017516649527405425752237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603183944619758382372974767738185027987787507718918286375639426497665079844666335155243963716529968603222461399684234956250320469045125381928883240790736413143334911 rfl
  have hInt118 : (573963865043273042469467638650693422973891901542266762038314705208290703300598592074213795251934542990735909661497074364148482909483308816070017516649527405425752237 : Int) * 1099511627776 ≤ (967711017765 : Int) * 652136776323894891183561762536351011099061200320023955913432599268514012431674778824026165712421660699911213862633273642615885731982032735043584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48952831704136508810586994798165983111273692601105669537793172770848932587008443668782201995891692096688752462949038686365565262936907353114700759209263586856665088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogUp - q11EdgeS004G014082P04LogDown) / q11EdgeS004G014082P04LogDown)) + ((q11EdgeS004G014082P04LogK : Rat) * L2.hi))) = N3.frac (967711017765) 1099511627776 := root129_rup_cert (967711017765 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082P04LogPositive.lo = N3.frac (967711017763) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G014082P04LogPositive.hi = N3.frac (967711017765) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (967711017763 : Int) * 1099511627776 = (967711017763 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogK : Rat) * L2.lo))) = q11EdgeS004G014082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (967711017765 : Int) * 1099511627776 = (967711017765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P04LogY * q11EdgeS004G014082P04LogP6) / ((1 : Rat) - (q11EdgeS004G014082P04LogY ^ 2))))) + ((q11EdgeS004G014082P04LogUp - q11EdgeS004G014082P04LogDown) / q11EdgeS004G014082P04LogDown)) + ((q11EdgeS004G014082P04LogK : Rat) * L2.hi))) = q11EdgeS004G014082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082P04LogValue : QI := ⟨((967711017763 : Rat) / 1099511627776), ((967711017765 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P04LogValue_exact : logI q11EdgeS004G014082P04LogArgument = q11EdgeS004G014082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P04LogArgument q11EdgeS004G014082P04LogK q11EdgeS004G014082P04LogPositive q11EdgeS004G014082P04LogValue q11EdgeS004G014082P04LogK_exact q11EdgeS004G014082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P04LogArgument = N3.frac (75713635561806824293200000745120763813650681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (75713635561806824293200000745120763813650681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75713635561806824293200000745120763813650680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P04LogPositive.lo = N3.frac (967711017763) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082P04LogPositive.hi = N3.frac (967711017765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082P04LogValue.lo = N3.frac (967711017763) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082P04LogValue.hi = N3.frac (967711017765) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (967711017763 : Int) * 1099511627776 = (967711017763 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082P04LogPositive.lo = q11EdgeS004G014082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (967711017765 : Int) * 1099511627776 = (967711017765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082P04LogPositive.hi = q11EdgeS004G014082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P04AtanMagnitude : Rat := ((7738609693853303513291 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082P04AtanReduced : Rat := ((3978386050650000000000 : Rat) / 7738609693853303513291)
def q11EdgeS004G014082P04AtanRatio : Rat := ((218162407446696486709 : Rat) / 19455605438356607026582)
def q11EdgeS004G014082P04AtanDown : Rat := ((3082300683 : Rat) / 274877906944)
def q11EdgeS004G014082P04AtanUp : Rat := ((12329202733 : Rat) / 1099511627776)
def q11EdgeS004G014082P04AtanIndex : Nat := 2
theorem q11EdgeS004G014082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P04AtanArgument = q11EdgeS004G014082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P04AtanArgument = N3.frac (7738609693853303513291) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (7738609693853303513291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7738609693853303513291 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P04AtanMagnitude = N3.frac (7738609693853303513291) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7738609693853303513291 : Int) * 3978386050650000000000 = (7738609693853303513291 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P04AtanArgument = q11EdgeS004G014082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P04AtanMagnitude = q11EdgeS004G014082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P04AtanMagnitude = N3.frac (7738609693853303513291) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (7738609693853303513291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3760223643203303513290 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (7738609693853303513291 : Int) = (3978386050650000000000 : Int) * 1 * (7738609693853303513291 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P04AtanMagnitude) = N3.frac (3978386050650000000000) (7738609693853303513291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P04AtanReduced = N3.frac (3978386050650000000000) (7738609693853303513291) := rfl
  have hInt14 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 7738609693853303513291 = (3978386050650000000000 : Int) * 7738609693853303513291 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P04AtanMagnitude) = q11EdgeS004G014082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P04AtanIndex_exact : atIdx q11EdgeS004G014082P04AtanReduced = q11EdgeS004G014082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P04AtanReduced = N3.frac (3978386050650000000000) (7738609693853303513291) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7738609693853303513291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7738609693853303513290 rfl
  have hInt12 : (1 : Int) * 7738609693853303513291 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24088478711346696486709 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7738609693853303513291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7738609693853303513290 rfl
  have hInt24 : (3 : Int) * 7738609693853303513291 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8611259323640089460127 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7738609693853303513291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7738609693853303513290 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3978386050650000000000 : Int) * 8 < (5 : Int) * 7738609693853303513291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6865960064066517566454 rfl
  have hBridge37 : q11EdgeS004G014082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G014082P04AtanIndex]
theorem q11EdgeS004G014082P04AtanRatio_exact : (q11EdgeS004G014082P04AtanReduced - (q11EdgeS004G014082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P04AtanReduced * ((q11EdgeS004G014082P04AtanIndex : Rat) / 4)) = q11EdgeS004G014082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P04AtanReduced = N3.frac (3978386050650000000000) (7738609693853303513291) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G014082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15477219387706607026582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 2 - (1 : Int) * 7738609693853303513291) * (15477219387706607026582 : Int) = (218162407446696486709 : Int) * 7738609693853303513291 * 2 := rfl
  have hBridge16 : (q11EdgeS004G014082P04AtanReduced - ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (218162407446696486709) (15477219387706607026582) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (1 : Int) * (7738609693853303513291 : Int) = (1989193025325000000000 : Int) * 7738609693853303513291 * 2 := rfl
  have hBridge22 : (q11EdgeS004G014082P04AtanReduced * ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1989193025325000000000) (7738609693853303513291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7738609693853303513291 + (1989193025325000000000 : Int) * 1) * (7738609693853303513291 : Int) = (9727802719178303513291 : Int) * 1 * 7738609693853303513291 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P04AtanReduced * ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9727802719178303513291) (7738609693853303513291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15477219387706607026582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7738609693853303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19455605438356607026582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9727802719178303513291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218162407446696486709 : Int) * 7738609693853303513291 * (19455605438356607026582 : Int) = (218162407446696486709 : Int) * 15477219387706607026582 * (9727802719178303513291 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P04AtanReduced - ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P04AtanReduced * ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218162407446696486709) (19455605438356607026582) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P04AtanRatio = N3.frac (218162407446696486709) (19455605438356607026582) := rfl
  have hInt35 : (19455605438356607026582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19455605438356607026582 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218162407446696486709 : Int) * 19455605438356607026582 = (218162407446696486709 : Int) * 19455605438356607026582 := rfl
  have hBridge38 : ((q11EdgeS004G014082P04AtanReduced - ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P04AtanReduced * ((q11EdgeS004G014082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P04AtanDown_exact : rdn q11EdgeS004G014082P04AtanRatio = q11EdgeS004G014082P04AtanDown := by
  have hBridge1 : q11EdgeS004G014082P04AtanRatio = N3.frac (218162407446696486709) (19455605438356607026582) := rfl
  have hInt2 : 0 < (19455605438356607026582 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12329202732 : Int) * 19455605438356607026582 ≤ (218162407446696486709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7947861112847748207160 rfl
  have hInt4 : (218162407446696486709 : Int) * 1099511627776 < ((12329202732 : Int)+1) * 19455605438356607026582 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11507744325508858819421 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P04AtanRatio) = N3.frac (12329202732) 1099511627776 := root129_rdn_cert (12329202732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12329202732 : Int) * 274877906944 = (3082300683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P04AtanRatio) = q11EdgeS004G014082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P04AtanUp_exact : rup q11EdgeS004G014082P04AtanRatio = q11EdgeS004G014082P04AtanUp := by
  have hBridge1 : q11EdgeS004G014082P04AtanRatio = N3.frac (218162407446696486709) (19455605438356607026582) := rfl
  have hInt2 : 0 < (19455605438356607026582 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12329202733 : Int)-1) * 19455605438356607026582 < (218162407446696486709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7947861112847748207159 rfl
  have hInt4 : (218162407446696486709 : Int) * 1099511627776 ≤ (12329202733 : Int) * 19455605438356607026582 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11507744325508858819422 rfl
  have hBridge5 : (rup q11EdgeS004G014082P04AtanRatio) = N3.frac (12329202733) 1099511627776 := root129_rup_cert (12329202733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P04AtanUp = N3.frac (12329202733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12329202733 : Int) * 1099511627776 = (12329202733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P04AtanRatio) = q11EdgeS004G014082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P04AtanH0 : Rat := ((12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881 : Rat) / (5 * 2 ^ 380))
def q11EdgeS004G014082P04AtanH1 : Rat := ((162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773 : Rat) / (15 * 2 ^ 304))
def q11EdgeS004G014082P04AtanH2 : Rat := ((431320408527677381001215793563222246739752227134702713468826024038521 : Rat) / (5 * 2 ^ 228))
def q11EdgeS004G014082P04AtanH3 : Rat := ((5708432505664789228567044221270720601404846181 : Rat) / (7 * 2 ^ 152))
def q11EdgeS004G014082P04AtanH4 : Rat := ((75550090526141250655645 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G014082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P04AtanP1 : Rat := ((9500577500422266489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G014082P04AtanP2 : Rat := ((90260972841529801008973103987732387121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G014082P04AtanP3 : Rat := ((857531367744463277140844312311938323219394031681173488169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G014082P04AtanP4 : Rat := ((8147043218299380320245392161781472501221484169554844709760481493749006668641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G014082P04AtanP5 : Rat := ((77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G014082P04AtanP6 : Rat := ((735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G014082P04AtanH6_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 6 0 = q11EdgeS004G014082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P04AtanH5_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 5 1 = q11EdgeS004G014082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9500577500422266489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH6)) = q11EdgeS004G014082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P04AtanDown ^ 2) 5 0 q11EdgeS004G014082P04AtanH6 q11EdgeS004G014082P04AtanH5 q11EdgeS004G014082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80f9ab2163c23ffe : q11EdgeS004G014082P04AtanH4 = N3.frac (75550090526141250655645) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanH4_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 4 2 = q11EdgeS004G014082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH4 = N3.frac (75550090526141250655645) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80f9ab2163c23ffe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9500577500422266489 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-863688863674751499 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH5) = N3.frac (-863688863674751499) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-863688863674751499 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75550090526141250655645 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH5)) = N3.frac (75550090526141250655645) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75550090526141250655645 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75550090526141250655645 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH5)) = q11EdgeS004G014082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P04AtanDown ^ 2) 4 1 q11EdgeS004G014082P04AtanH5 q11EdgeS004G014082P04AtanH4 q11EdgeS004G014082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21dd501728cd33fd : q11EdgeS004G014082P04AtanH3 = N3.frac (5708432505664789228567044221270720601404846181) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanH3_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 3 3 = q11EdgeS004G014082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH3 = N3.frac (5708432505664789228567044221270720601404846181) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21dd501728cd33fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P04AtanH4 = N3.frac (75550090526141250655645) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80f9ab2163c23ffe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9500577500422266489 : Int) * (75550090526141250655645 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-79752165578613666585665218179992018020045 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH4) = N3.frac (-79752165578613666585665218179992018020045) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-79752165578613666585665218179992018020045 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5708432505664789228567044221270720601404846181 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH4)) = N3.frac (5708432505664789228567044221270720601404846181) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5708432505664789228567044221270720601404846181 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5708432505664789228567044221270720601404846181 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH4)) = q11EdgeS004G014082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P04AtanDown ^ 2) 3 2 q11EdgeS004G014082P04AtanH4 q11EdgeS004G014082P04AtanH3 q11EdgeS004G014082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f45b41d3a916b0a4 : q11EdgeS004G014082P04AtanH2 = N3.frac (431320408527677381001215793563222246739752227134702713468826024038521) (((5 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanH2_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 2 4 = q11EdgeS004G014082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH2 = N3.frac (431320408527677381001215793563222246739752227134702713468826024038521) (((5 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f45b41d3a916b0a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P04AtanH3 = N3.frac (5708432505664789228567044221270720601404846181) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21dd501728cd33fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9500577500422266489 : Int) * (5708432505664789228567044221270720601404846181 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (-7747629346571142691289565818368807688416725189289245766347989787 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH3) = N3.frac (-7747629346571142691289565818368807688416725189289245766347989787) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 228 : Nat) : Int) + (-7747629346571142691289565818368807688416725189289245766347989787 : Int) * 5) * (((5 * 2 ^ 228 : Nat) : Int) : Int) = (431320408527677381001215793563222246739752227134702713468826024038521 : Int) * 5 * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH3)) = N3.frac (431320408527677381001215793563222246739752227134702713468826024038521) (((5 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (431320408527677381001215793563222246739752227134702713468826024038521 : Int) * ((5 * 2 ^ 228 : Nat) : Int) = (431320408527677381001215793563222246739752227134702713468826024038521 : Int) * ((5 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH3)) = q11EdgeS004G014082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P04AtanDown ^ 2) 2 3 q11EdgeS004G014082P04AtanH3 q11EdgeS004G014082P04AtanH2 q11EdgeS004G014082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_570803a4a6e7263b : q11EdgeS004G014082P04AtanH1 = N3.frac (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773) (((15 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanH1_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 1 5 = q11EdgeS004G014082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH1 = N3.frac (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773) (((15 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_570803a4a6e7263b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P04AtanH2 = N3.frac (431320408527677381001215793563222246739752227134702713468826024038521) (((5 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f45b41d3a916b0a4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-9500577500422266489 : Int) * (431320408527677381001215793563222246739752227134702713468826024038521 : Int) * (((5 * 2 ^ 304 : Nat) : Int) : Int) = (-4097792968730992007742106227971492802754429022348332938452976920270085922000075863422769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((5 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH2) = N3.frac (-4097792968730992007742106227971492802754429022348332938452976920270085922000075863422769) (((5 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 304 : Nat) : Int) + (-4097792968730992007742106227971492802754429022348332938452976920270085922000075863422769 : Int) * 3) * (((15 * 2 ^ 304 : Nat) : Int) : Int) = (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773 : Int) * 3 * ((5 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH2)) = N3.frac (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773) (((15 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773 : Int) * ((15 * 2 ^ 304 : Nat) : Int) = (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773 : Int) * ((15 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH2)) = q11EdgeS004G014082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P04AtanDown ^ 2) 1 4 q11EdgeS004G014082P04AtanH2 q11EdgeS004G014082P04AtanH1 q11EdgeS004G014082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3680bccd4b25b91 : q11EdgeS004G014082P04AtanH0 = N3.frac (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881) (((5 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanH0_exact : hsum (-q11EdgeS004G014082P04AtanDown ^ 2) 0 6 = q11EdgeS004G014082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge8 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (-9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P04AtanH0 = N3.frac (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881) (((5 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b3680bccd4b25b91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P04AtanH1 = N3.frac (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773) (((15 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_570803a4a6e7263b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-9500577500422266489 : Int) * (162950584727852693925452428754066338405709208206207855052075877017589693723300936267081521773 : Int) * (((5 * 2 ^ 380 : Nat) : Int) : Int) = (-516041552982029832838689133171442704330389670739459464311739594814380247056432497346364106756745729325287254999 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((15 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH1) = N3.frac (-516041552982029832838689133171442704330389670739459464311739594814380247056432497346364106756745729325287254999) (((5 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 380 : Nat) : Int) + (-516041552982029832838689133171442704330389670739459464311739594814380247056432497346364106756745729325287254999 : Int) * 1) * (((5 * 2 ^ 380 : Nat) : Int) : Int) = (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881 : Int) * 1 * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH1)) = N3.frac (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881) (((5 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881 : Int) * ((5 * 2 ^ 380 : Nat) : Int) = (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881 : Int) * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P04AtanDown ^ 2)) * q11EdgeS004G014082P04AtanH1)) = q11EdgeS004G014082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P04AtanDown ^ 2) 0 5 q11EdgeS004G014082P04AtanH1 q11EdgeS004G014082P04AtanH0 q11EdgeS004G014082P04AtanH1_exact hBridge33
theorem q11EdgeS004G014082P04AtanP0_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fbffa72c59f18eea : q11EdgeS004G014082P04AtanP1 = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanP1_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP1 = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fbffa72c59f18eea
  have hBridge2 : q11EdgeS004G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge10 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9500577500422266489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04AtanP0 * (q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9500577500422266489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (9500577500422266489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P04AtanP0 * (q11EdgeS004G014082P04AtanDown ^ 2)) = q11EdgeS004G014082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04AtanDown ^ 2) 0 q11EdgeS004G014082P04AtanP0 q11EdgeS004G014082P04AtanP1 q11EdgeS004G014082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_afd32166d203ac16 : q11EdgeS004G014082P04AtanP2 = N3.frac (90260972841529801008973103987732387121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanP2_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP2 = N3.frac (90260972841529801008973103987732387121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_afd32166d203ac16
  have hBridge2 : q11EdgeS004G014082P04AtanP1 = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fbffa72c59f18eea
  have hBridge3 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge10 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9500577500422266489 : Int) * (9500577500422266489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (90260972841529801008973103987732387121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04AtanP1 * (q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (90260972841529801008973103987732387121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90260972841529801008973103987732387121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (90260972841529801008973103987732387121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P04AtanP1 * (q11EdgeS004G014082P04AtanDown ^ 2)) = q11EdgeS004G014082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04AtanDown ^ 2) 1 q11EdgeS004G014082P04AtanP1 q11EdgeS004G014082P04AtanP2 q11EdgeS004G014082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9fb3ddd26c960254 : q11EdgeS004G014082P04AtanP3 = N3.frac (857531367744463277140844312311938323219394031681173488169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanP3_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP3 = N3.frac (857531367744463277140844312311938323219394031681173488169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9fb3ddd26c960254
  have hBridge2 : q11EdgeS004G014082P04AtanP2 = N3.frac (90260972841529801008973103987732387121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_afd32166d203ac16
  have hBridge3 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge10 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90260972841529801008973103987732387121 : Int) * (9500577500422266489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (857531367744463277140844312311938323219394031681173488169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04AtanP2 * (q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (857531367744463277140844312311938323219394031681173488169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (857531367744463277140844312311938323219394031681173488169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (857531367744463277140844312311938323219394031681173488169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P04AtanP2 * (q11EdgeS004G014082P04AtanDown ^ 2)) = q11EdgeS004G014082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04AtanDown ^ 2) 2 q11EdgeS004G014082P04AtanP2 q11EdgeS004G014082P04AtanP3 q11EdgeS004G014082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb563113304b41a2 : q11EdgeS004G014082P04AtanP4 = N3.frac (8147043218299380320245392161781472501221484169554844709760481493749006668641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanP4_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP4 = N3.frac (8147043218299380320245392161781472501221484169554844709760481493749006668641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fb563113304b41a2
  have hBridge2 : q11EdgeS004G014082P04AtanP3 = N3.frac (857531367744463277140844312311938323219394031681173488169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9fb3ddd26c960254
  have hBridge3 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge10 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (857531367744463277140844312311938323219394031681173488169 : Int) * (9500577500422266489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8147043218299380320245392161781472501221484169554844709760481493749006668641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04AtanP3 * (q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (8147043218299380320245392161781472501221484169554844709760481493749006668641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8147043218299380320245392161781472501221484169554844709760481493749006668641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8147043218299380320245392161781472501221484169554844709760481493749006668641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P04AtanP3 * (q11EdgeS004G014082P04AtanDown ^ 2)) = q11EdgeS004G014082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04AtanDown ^ 2) 3 q11EdgeS004G014082P04AtanP3 q11EdgeS004G014082P04AtanP4 q11EdgeS004G014082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e0eae7efacbe828 : q11EdgeS004G014082P04AtanP5 = N3.frac (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanP5_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP5 = N3.frac (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e0eae7efacbe828
  have hBridge2 : q11EdgeS004G014082P04AtanP4 = N3.frac (8147043218299380320245392161781472501221484169554844709760481493749006668641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fb563113304b41a2
  have hBridge3 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge10 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8147043218299380320245392161781472501221484169554844709760481493749006668641 : Int) * (9500577500422266489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04AtanP4 * (q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P04AtanP4 * (q11EdgeS004G014082P04AtanDown ^ 2)) = q11EdgeS004G014082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04AtanDown ^ 2) 4 q11EdgeS004G014082P04AtanP4 q11EdgeS004G014082P04AtanP5 q11EdgeS004G014082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0cf72c842d97eae : q11EdgeS004G014082P04AtanP6 = N3.frac (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanP6_exact : (q11EdgeS004G014082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P04AtanP6 = N3.frac (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c0cf72c842d97eae
  have hBridge2 : q11EdgeS004G014082P04AtanP5 = N3.frac (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5e0eae7efacbe828
  have hBridge3 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3082300683 : Int) * (3082300683 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (9500577500422266489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P04AtanDown ^ 2) = (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanDown) := pow_two q11EdgeS004G014082P04AtanDown
  have hBridge10 : (q11EdgeS004G014082P04AtanDown ^ 2) = N3.frac (9500577500422266489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77401615494742904269988707129603134928557137396219786997191465837208985954755508670704621471449 : Int) * (9500577500422266489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P04AtanP5 * (q11EdgeS004G014082P04AtanDown ^ 2)) = N3.frac (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P04AtanP5 * (q11EdgeS004G014082P04AtanDown ^ 2)) = q11EdgeS004G014082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P04AtanDown ^ 2) 5 q11EdgeS004G014082P04AtanP5 q11EdgeS004G014082P04AtanP6 q11EdgeS004G014082P04AtanP5_exact hBridge19
def q11EdgeS004G014082P04AtanSeries : QI := ⟨((37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449 : Rat) / (65 * 2 ^ 494)), ((37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039 : Rat) / (65 * 2 ^ 494))⟩
def q11EdgeS004G014082P04AtanShifted : QI := ⟨((150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169 : Rat) / (6198883056640625 * 2 ^ 494)), ((30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203 : Rat) / (1239776611328125 * 2 ^ 494))⟩
def q11EdgeS004G014082P04AtanPositive : QI := ⟨((69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013 : Rat) / (1239776611328125 * 2 ^ 494)), ((347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391 : Rat) / (6198883056640625 * 2 ^ 494))⟩
def q11EdgeS004G014082P04AtanValue : QI := ⟨((602497101437 : Rat) / 549755813888), ((301248550719 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bd636a092f6b1d1f : q11EdgeS004G014082P04AtanSeries.lo = N3.frac (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0ef7ba5740e8888 : q11EdgeS004G014082P04AtanSeries.hi = N3.frac (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039) (((65 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanSeries_exact : atser q11EdgeS004G014082P04AtanRatio = q11EdgeS004G014082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P04AtanRatio q11EdgeS004G014082P04AtanDown q11EdgeS004G014082P04AtanUp q11EdgeS004G014082P04AtanH0 q11EdgeS004G014082P04AtanP6 q11EdgeS004G014082P04AtanSeries
    q11EdgeS004G014082P04AtanDown_exact q11EdgeS004G014082P04AtanUp_exact q11EdgeS004G014082P04AtanH0_exact q11EdgeS004G014082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P04AtanDown = N3.frac (3082300683) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G014082P04AtanUp = N3.frac (12329202733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P04AtanH0 = N3.frac (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881) (((5 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b3680bccd4b25b91
  have hBridge7 : q11EdgeS004G014082P04AtanP6 = N3.frac (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c0cf72c842d97eae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3082300683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3082300683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G014082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (3082300683 : Int) * (12312610894820292724004361342161707871383088132349712624269529949231973673345821883569611840544779392022745959715881 : Int) * (((5 * 2 ^ 418 : Nat) : Int) : Int) = (37951168970617829425458573459923828868410568704990713616639694538606667778791845686922961054156060612116034623167750492246723 : Int) * 274877906944 * ((5 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanH0) = N3.frac (37951168970617829425458573459923828868410568704990713616639694538606667778791845686922961054156060612116034623167750492246723) (((5 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3082300683 : Int) * (735360046665689913010001720353348367060980830760609381644502134852638247899407887736316157397452759462322782972561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) = N3.frac (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) / (13 : Rat)) = N3.frac (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((37951168970617829425458573459923828868410568704990713616639694538606667778791845686922961054156060612116034623167750492246723 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163 : Int) * ((5 * 2 ^ 418 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449 : Int) * ((5 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanH0) - ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) / (13 : Rat))) = N3.frac (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((37951168970617829425458573459923828868410568704990713616639694538606667778791845686922961054156060612116034623167750492246723 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2266600774088567891536938888476300673128995917303333706539056593451244975852268247665234615850104142950952226722785540559163 : Int) * ((5 * 2 ^ 418 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (37277620293174171655647736264730039252891918431847251259381106302591517909046195243162154470093302357914380260077540372104572740756524909741772183079 : Int) * ((5 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanH0) + ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) / (13 : Rat))) = N3.frac (37277620293174171655647736264730039252891918431847251259381106302591517909046195243162154470093302357914380260077540372104572740756524909741772183079) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12329202733 : Int) * 274877906944 - (3082300683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G014082P04AtanUp - q11EdgeS004G014082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((37277620293174171655647736264730039252891918431847251259381106302591517909046195243162154470093302357914380260077540372104572740756524909741772183079 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 494 : Nat) : Int)) * (((65 * 2 ^ 494 : Nat) : Int) : Int) = (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039 : Int) * ((65 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanH0) + ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P04AtanUp - q11EdgeS004G014082P04AtanDown)) = N3.frac (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039) (((65 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G014082P04AtanSeries.lo = N3.frac (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd636a092f6b1d1f
  have hBridge52 : q11EdgeS004G014082P04AtanSeries.hi = N3.frac (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0ef7ba5740e8888
  have hInt53 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanH0) - ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) / (13 : Rat))) = q11EdgeS004G014082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039 : Int) * ((65 * 2 ^ 494 : Nat) : Int) = (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039 : Int) * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanH0) + ((q11EdgeS004G014082P04AtanDown * q11EdgeS004G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P04AtanUp - q11EdgeS004G014082P04AtanDown)) = q11EdgeS004G014082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c02dd1e0481287b : q11EdgeS004G014082P04AtanShifted.lo = N3.frac (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_564bc355729831f8 : q11EdgeS004G014082P04AtanShifted.hi = N3.frac (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanShifted_exact : atanS q11EdgeS004G014082P04AtanReduced = q11EdgeS004G014082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P04AtanReduced q11EdgeS004G014082P04AtanRatio q11EdgeS004G014082P04AtanIndex q11EdgeS004G014082P04AtanSeries q11EdgeS004G014082P04AtanShifted
    q11EdgeS004G014082P04AtanIndex_exact q11EdgeS004G014082P04AtanRatio_exact q11EdgeS004G014082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P04AtanSeries.lo = N3.frac (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd636a092f6b1d1f
  have hBridge9 : q11EdgeS004G014082P04AtanSeries.hi = N3.frac (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039) (((65 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0ef7ba5740e8888
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt12 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((463647609000806116214 : Int) * ((65 * 2 ^ 494 : Nat) : Int) + (37277620293174171655647713598722298367213003062458366496374375012632344875709129852596219957643543835231903607731381871063143231234257681886366591449 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) = (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169 : Int) * 1000000000000000000000 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G014082P04AtanSeries.lo) = N3.frac (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((65 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt17 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt18 : ((463647609000806116215 : Int) * ((65 * 2 ^ 494 : Nat) : Int) + (37277620296197820748717460929415226293706017294758399319840349433362517137637654681713889831130257128883636692810312461986640040960028852516809152039 : Int) * 1000000000000000000000) * (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) = (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203 : Int) * 1000000000000000000000 * ((65 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G014082P04AtanSeries.hi) = N3.frac (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P04AtanShifted.lo = N3.frac (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c02dd1e0481287b
  have hBridge21 : q11EdgeS004G014082P04AtanShifted.hi = N3.frac (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_564bc355729831f8
  have hInt22 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) = (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G014082P04AtanSeries.lo) = q11EdgeS004G014082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt27 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt28 : (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) = (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G014082P04AtanSeries.hi) = q11EdgeS004G014082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e9c2abe8483610ff : q11EdgeS004G014082P04AtanPositive.lo = N3.frac (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b13684980340685 : q11EdgeS004G014082P04AtanPositive.hi = N3.frac (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P04AtanPositive_exact : atanP q11EdgeS004G014082P04AtanMagnitude = q11EdgeS004G014082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P04AtanMagnitude q11EdgeS004G014082P04AtanReduced q11EdgeS004G014082P04AtanShifted q11EdgeS004G014082P04AtanPositive
    q11EdgeS004G014082P04AtanReduced_exact q11EdgeS004G014082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P04AtanMagnitude = N3.frac (7738609693853303513291) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (7738609693853303513291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3760223643203303513290 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P04AtanShifted.lo = N3.frac (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c02dd1e0481287b
  have hBridge24 : q11EdgeS004G014082P04AtanShifted.hi = N3.frac (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_564bc355729831f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt32 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) - (30111148972196833366794194801196956072067432663559985710058106042040529687312867838107201144591450074445211488269015112546659837533462233394832617854171521874288203 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) = (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013 : Int) * 100000000000000000000 * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P04AtanShifted.hi) = N3.frac (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt42 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt43 : ((314159265358979323847 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) - (150555744860695809185465354511848213529394517289458581503206103187388597767967356937953426514539337804281048755985366109100003546884685552068884040659272483227052169 : Int) * 200000000000000000000) * (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) = (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391 : Int) * 200000000000000000000 * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P04AtanShifted.lo) = N3.frac (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P04AtanPositive.lo = N3.frac (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9c2abe8483610ff
  have hBridge46 : q11EdgeS004G014082P04AtanPositive.hi = N3.frac (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b13684980340685
  have hInt47 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) = (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P04AtanShifted.hi) = q11EdgeS004G014082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt52 : (((6198883056640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt53 : (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) = (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P04AtanShifted.lo) = q11EdgeS004G014082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P04AtanValue_exact : atanI q11EdgeS004G014082P04AtanArgument = q11EdgeS004G014082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P04AtanArgument q11EdgeS004G014082P04AtanMagnitude q11EdgeS004G014082P04AtanPositive q11EdgeS004G014082P04AtanValue
    q11EdgeS004G014082P04AtanMagnitude_exact q11EdgeS004G014082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P04AtanArgument = N3.frac (7738609693853303513291) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (7738609693853303513291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7738609693853303513291 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P04AtanPositive.lo = N3.frac (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013) (((1239776611328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9c2abe8483610ff
  have hBridge10 : q11EdgeS004G014082P04AtanPositive.hi = N3.frac (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391) (((6198883056640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b13684980340685
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1204994202874 : Int) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) ≤ (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11362961665920848371968518770204229655106786834505869220122911461846148631138328896571426550810805051156649819752002073054224448127262731384782050354154257764057088 rfl
  have hInt13 : (69493858884330515637587333123002678300903122992203305286134671642340369891771334024731529642107990805150691026557896989914499028181419848184950007695348142852121013 : Int) * 1099511627776 < ((1204994202874 : Int)+1) * ((1239776611328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52047555762372743827970174959969460930411612938376357281703714280544214813638160262122291167666375613027334718651569954509562557858280563899237149645845742235942911 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P04AtanPositive.lo) = N3.frac (1204994202874) 1099511627776 := root129_rdn_cert (1204994202874 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6198883056640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt16 : ((1204994202876 : Int)-1) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) < (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56814810421224655634061032078734484232877852984765041023050906494550996274093367906982260403176479590872733457206779180045034245392896740489463163414420533769404415 rfl
  have hInt17 : (347469294421940935838027548044857298140456728332612215742395745228837955789999318019799986505077278822665806761111123919810390395149814156519123762237964422787094391 : Int) * 1099511627776 ≤ (1204994202876 : Int) * ((6198883056640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260237776720243305365632436572133968694714145879646091486082222217400820949789077886486328189209423730047189234811080957773900784534819735930632836585579466230595584 rfl
  have hBridge18 : (rup q11EdgeS004G014082P04AtanPositive.hi) = N3.frac (1204994202876) 1099511627776 := root129_rup_cert (1204994202876 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P04AtanValue.lo = N3.frac (602497101437) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G014082P04AtanValue.hi = N3.frac (301248550719) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1204994202874 : Int) * 549755813888 = (602497101437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P04AtanPositive.lo) = q11EdgeS004G014082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1204994202876 : Int) * 274877906944 = (301248550719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P04AtanPositive.hi) = q11EdgeS004G014082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P04 : EV := ⟨⟨((1321005443 : Rat) / 274877906944), ((330251361 : Rat) / 68719476736)⟩, ⟨((967711017763 : Rat) / 2199023255552), ((967711017765 : Rat) / 2199023255552)⟩, ⟨((602497101437 : Rat) / 549755813888), ((301248550719 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G014082P04AtU_exact : edge q11EdgeS004G014082P04U q11EdgeS004G014082Y = q11EdgeS004G014082P04 := by
  refine q11Edge082_exact q11EdgeS004G014082P04U q11EdgeS004G014082Y q11EdgeS004G014082P04LogArgument q11EdgeS004G014082P04AtanArgument q11EdgeS004G014082P04LogValue q11EdgeS004G014082P04AtanValue q11EdgeS004G014082P04
    q11EdgeS004G014082P04LogArgument_exact q11EdgeS004G014082P04AtanArgument_exact q11EdgeS004G014082P04LogValue_exact q11EdgeS004G014082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P04U = N3.frac (7738609693853303513291) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (7738609693853303513291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7738609693853303513291 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P04LogValue.lo = N3.frac (967711017763) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082P04LogValue.hi = N3.frac (967711017765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (967711017763 : Int) * (2199023255552 : Int) = (967711017763 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) = N3.frac (967711017763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (967711017765 : Int) * (2199023255552 : Int) = (967711017765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) = N3.frac (967711017765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P04AtanValue.lo = N3.frac (602497101437) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G014082P04AtanValue.hi = N3.frac (301248550719) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((967711017763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1231312237789 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1231312237789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7738609693853303513291 : Int) * (-1231312237789 : Int) * (12322518988333324222053839011840000 : Int) = (-9528644819514159347240556913953599 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9528644819514159347240556913953599) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (602497101437 : Int) * (4813483979817704774239780864 : Int) = (3745259474865654484037578125 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.lo) = N3.frac (3745259474865654484037578125) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9528644819514159347240556913953599 : Int) * 4813483979817704774239780864 + (3745259474865654484037578125 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (59219436141916131895643086046401 : Int) * 12322518988333324222053839011840000 * 4813483979817704774239780864 := rfl
  have hBridge57 : ((q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.lo)) = N3.frac (59219436141916131895643086046401) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((967711017765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1231312237787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1231312237787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7738609693853303513291 : Int) * (-1231312237787 : Int) * (12322518988333324222053839011840000 : Int) = (-9528644819498682127852850306927017 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9528644819498682127852850306927017) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (301248550719 : Int) * (2406741989908852387119890432 : Int) = (1872629737435935356120859375 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.hi) = N3.frac (1872629737435935356120859375) (2406741989908852387119890432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9528644819498682127852850306927017 : Int) * 2406741989908852387119890432 + (1872629737435935356120859375 : Int) * 12322518988333324222053839011840000) * (12322518988333324222053839011840000 : Int) = (59219436173306895485949693072983 : Int) * 12322518988333324222053839011840000 * 2406741989908852387119890432 := rfl
  have hBridge77 : ((q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.hi)) = N3.frac (59219436173306895485949693072983) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5284021772 : Int) * 12322518988333324222053839011840000 ≤ (59219436141916131895643086046401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8138392341784594206452869995954176 rfl
  have hInt80 : (59219436141916131895643086046401 : Int) * 1099511627776 < ((5284021772 : Int)+1) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4184126646548730015600969015885823 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.lo))) = N3.frac (5284021772) 1099511627776 := root129_rdn_cert (5284021772 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5284021776 : Int)-1) * 12322518988333324222053839011840000 < (59219436173306895485949693072983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5685344949094233007016087081975807 rfl
  have hInt84 : (59219436173306895485949693072983 : Int) * 1099511627776 ≤ (5284021776 : Int) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6637174039239091215037751929864192 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.hi))) = N3.frac (5284021776) 1099511627776 := root129_rup_cert (5284021776 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P04.g.lo = N3.frac (1321005443) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5284021772 : Int) * 274877906944 = (1321005443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.lo))) = q11EdgeS004G014082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P04.g.hi = N3.frac (330251361) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5284021776 : Int) * 68719476736 = (330251361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P04AtanValue.hi))) = q11EdgeS004G014082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P04.l.lo = N3.frac (967711017763) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (967711017763 : Int) * 2199023255552 = (967711017763 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.lo) = q11EdgeS004G014082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P04.l.hi = N3.frac (967711017765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (967711017765 : Int) * 2199023255552 = (967711017765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P04LogValue.hi) = q11EdgeS004G014082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P04.a.lo = N3.frac (602497101437) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (602497101437 : Int) * 549755813888 = (602497101437 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G014082P04AtanValue.lo = q11EdgeS004G014082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P04.a.hi = N3.frac (301248550719) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (301248550719 : Int) * 274877906944 = (301248550719 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G014082P04AtanValue.hi = q11EdgeS004G014082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P04_exact : edge (q11EdgeS004G014082X - pinnedEdge 4) q11EdgeS004G014082Y = q11EdgeS004G014082P04 := by
  rw [q11EdgeS004G014082P04U_exact]
  exact q11EdgeS004G014082P04AtU_exact

end Li2Lean.P0.Q11Data
end
