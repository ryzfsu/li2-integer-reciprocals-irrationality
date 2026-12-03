/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P02U : Rat := ((568200247167583230061 : Rat) / 354871197835153445000)
def q11EdgeS004G017082P02LogArgument : Rat := ((392288645433592730994426439131678054063721 : Rat) / 125933567052956615109128606695368025000000)
def q11EdgeS004G017082P02AtanArgument : Rat := ((568200247167583230061 : Rat) / 263509249462500000000)
theorem q11EdgeS004G017082P02U_exact : q11EdgeS004G017082X - pinnedEdge 2 = q11EdgeS004G017082P02U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (16 : Int) * 354871197835153445000) * (354871197835153445000 : Int) = (568200247167583230061 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 2) = N3.frac (568200247167583230061) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P02U = N3.frac (568200247167583230061) (354871197835153445000) := rfl
  have hInt9 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (568200247167583230061 : Int) * 354871197835153445000 = (568200247167583230061 : Int) * 354871197835153445000 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 2) = q11EdgeS004G017082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P02LogArgument_exact : q11EdgeS004G017082P02U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P02LogArgument := by
  have hBridge1 : q11EdgeS004G017082P02U = N3.frac (568200247167583230061) (354871197835153445000) := rfl
  have hInt2 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568200247167583230061 : Int) * (568200247167583230061 : Int) * (125933567052956615109128606695368025000000 : Int) = (322851520881302674455520189131678054063721 : Int) * 354871197835153445000 * 354871197835153445000 := rfl
  have hBridge6 : (q11EdgeS004G017082P02U * q11EdgeS004G017082P02U) = N3.frac (322851520881302674455520189131678054063721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02U ^ 2) = (q11EdgeS004G017082P02U * q11EdgeS004G017082P02U) := pow_two q11EdgeS004G017082P02U
  have hBridge8 : (q11EdgeS004G017082P02U ^ 2) = N3.frac (322851520881302674455520189131678054063721) (125933567052956615109128606695368025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((322851520881302674455520189131678054063721 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 125933567052956615109128606695368025000000) * (125933567052956615109128606695368025000000 : Int) = (392288645433592730994426439131678054063721 : Int) * 125933567052956615109128606695368025000000 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P02U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (392288645433592730994426439131678054063721) (125933567052956615109128606695368025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P02LogArgument = N3.frac (392288645433592730994426439131678054063721) (125933567052956615109128606695368025000000) := rfl
  have hInt23 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392288645433592730994426439131678054063721 : Int) * 125933567052956615109128606695368025000000 = (392288645433592730994426439131678054063721 : Int) * 125933567052956615109128606695368025000000 := rfl
  have hBridge26 : ((q11EdgeS004G017082P02U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P02AtanArgument_exact : q11EdgeS004G017082P02U / q11EdgeS004G017082Y = q11EdgeS004G017082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P02U = N3.frac (568200247167583230061) (354871197835153445000) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (568200247167583230061 : Int) * 70974239567030689 * (263509249462500000000 : Int) = (568200247167583230061 : Int) * 354871197835153445000 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P02U / q11EdgeS004G017082Y) = N3.frac (568200247167583230061) (263509249462500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P02AtanArgument = N3.frac (568200247167583230061) (263509249462500000000) := rfl
  have hInt10 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (568200247167583230061 : Int) * 263509249462500000000 = (568200247167583230061 : Int) * 263509249462500000000 := rfl
  have hBridge13 : (q11EdgeS004G017082P02U / q11EdgeS004G017082Y) = q11EdgeS004G017082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P02LogK : Int := 2
def q11EdgeS004G017082P02LogDown : Rat := ((428128434293 : Rat) / 549755813888)
def q11EdgeS004G017082P02LogUp : Rat := ((856256868587 : Rat) / 1099511627776)
def q11EdgeS004G017082P02LogY : Rat := ((-121627379595 : Rat) / 977884248181)
theorem q11EdgeS004G017082P02LogK_exact : logRed q11EdgeS004G017082P02LogArgument = q11EdgeS004G017082P02LogK := by
  have hBridge1 : q11EdgeS004G017082P02LogArgument = N3.frac (392288645433592730994426439131678054063721) (125933567052956615109128606695368025000000) := rfl
  have hInt2 : (125933567052956615109128606695368025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15692211500829424208855936097954654313319 : Int) * 392288645433592730994426439131678054063721 + (48881934638833808626660801340236695725469 : Int) * 125933567052956615109128606695368025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P02LogArgument.num = (392288645433592730994426439131678054063721 : Int) ∧ q11EdgeS004G017082P02LogArgument.den = (125933567052956615109128606695368025000000 : Nat) := N3.canonical hInt2 (-15692211500829424208855936097954654313319) (48881934638833808626660801340236695725469) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 392288645433592730994426439131678054063721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (392288645433592730994426439131678054063721 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 392288645433592730994426439131678054063721 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 125933567052956615109128606695368025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (125933567052956615109128606695368025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 125933567052956615109128606695368025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392288645433592730994426439131678054063721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (392288645433592730994426439131678054063721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P02LogArgument / pow2z (2 : Int)) = N3.frac (392288645433592730994426439131678054063721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (503734268211826460436514426781472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503734268211826460436514426781472099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (392288645433592730994426439131678054063721 : Int) * 3 ≤ (4 : Int) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 838071136546527648762778389730854237808837 rfl
  have hBridge42 : (q11EdgeS004G017082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (503734268211826460436514426781472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503734268211826460436514426781472099999999 rfl
  have hInt45 : (2 : Int) * 503734268211826460436514426781472100000000 ≤ (392288645433592730994426439131678054063721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169397399877125272110250463832089962191163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 392288645433592730994426439131678054063721 : Int) - (Nat.log2 125933567052956615109128606695368025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G017082P02LogDown_exact : rdn (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK) = q11EdgeS004G017082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogArgument = N3.frac (392288645433592730994426439131678054063721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392288645433592730994426439131678054063721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (392288645433592730994426439131678054063721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK) = N3.frac (392288645433592730994426439131678054063721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (503734268211826460436514426781472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (856256868586 : Int) * 503734268211826460436514426781472100000000 ≤ (392288645433592730994426439131678054063721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212886222497039544646646360652557737514496 rfl
  have hInt18 : (392288645433592730994426439131678054063721 : Int) * 1099511627776 < ((856256868586 : Int)+1) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290848045714786915789868066128914362485503 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK)) = N3.frac (856256868586) 1099511627776 := root129_rdn_cert (856256868586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P02LogDown = N3.frac (428128434293) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856256868586 : Int) * 549755813888 = (428128434293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK)) = q11EdgeS004G017082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P02LogUp_exact : rup (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK) = q11EdgeS004G017082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G017082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogArgument = N3.frac (392288645433592730994426439131678054063721) (125933567052956615109128606695368025000000) := rfl
  have hInt10 : (125933567052956615109128606695368025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (503734268211826460436514426781472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (392288645433592730994426439131678054063721 : Int) * 1 * (503734268211826460436514426781472100000000 : Int) = (392288645433592730994426439131678054063721 : Int) * 125933567052956615109128606695368025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK) = N3.frac (392288645433592730994426439131678054063721) (503734268211826460436514426781472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (503734268211826460436514426781472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((856256868587 : Int)-1) * 503734268211826460436514426781472100000000 < (392288645433592730994426439131678054063721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212886222497039544646646360652557737514495 rfl
  have hInt18 : (392288645433592730994426439131678054063721 : Int) * 1099511627776 ≤ (856256868587 : Int) * 503734268211826460436514426781472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290848045714786915789868066128914362485504 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK)) = N3.frac (856256868587) 1099511627776 := root129_rup_cert (856256868587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P02LogUp = N3.frac (856256868587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856256868587 : Int) * 1099511627776 = (856256868587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P02LogArgument / pow2z q11EdgeS004G017082P02LogK)) = q11EdgeS004G017082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P02LogY_exact : logCoordinate q11EdgeS004G017082P02LogDown = q11EdgeS004G017082P02LogY := by
  have hBridge1 : q11EdgeS004G017082P02LogDown = N3.frac (428128434293) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((428128434293 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-121627379595 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P02LogDown - (1 : Rat)) = N3.frac (-121627379595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((428128434293 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (977884248181 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P02LogDown + (1 : Rat)) = N3.frac (977884248181) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-121627379595 : Int) * 549755813888 * (977884248181 : Int) = (-121627379595 : Int) * 549755813888 * (977884248181 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P02LogDown - (1 : Rat)) / (q11EdgeS004G017082P02LogDown + (1 : Rat))) = N3.frac (-121627379595) (977884248181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P02LogDown = ((q11EdgeS004G017082P02LogDown - (1 : Rat)) / (q11EdgeS004G017082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P02LogDown = N3.frac (-121627379595) (977884248181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt23 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-121627379595 : Int) * 977884248181 = (-121627379595 : Int) * 977884248181 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P02LogDown = q11EdgeS004G017082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P02LogH0 : Rat := ((61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652 : Rat) / 61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677)
def q11EdgeS004G017082P02LogH1 : Rat := ((64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837 : Rat) / 193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071)
def q11EdgeS004G017082P02LogH2 : Rat := ((68084125538020823817938632694837160395530652261160497193389872613702710112 : Rat) / 336655281987758013886289530777842196769712463291140058283099053688430806185)
def q11EdgeS004G017082P02LogH3 : Rat := ((10181274497301789953249964627386542663131831441031 : Rat) / 70411002430252863026783097572379165373116859344317)
def q11EdgeS004G017082P02LogH4 : Rat := ((10651972606450031621172596 : Rat) / 94669502681211440579067339)
def q11EdgeS004G017082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P02LogP1 : Rat := ((14793219467146222364025 : Rat) / 956257602840519601808761)
def q11EdgeS004G017082P02LogP2 : Rat := ((218839342203153963133032161929091059614200625 : Rat) / 914428602990296922425754513927002147702816355121)
def q11EdgeS004G017082P02LogP3 : Rat := ((3237338417257171082176392812886885794984078494549847494848132515625 : Rat) / 874429303864306529574778002020369342258993411145818333202854684905015081)
def q11EdgeS004G017082P02LogP4 : Rat := ((47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625 : Rat) / 836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641)
def q11EdgeS004G017082P02LogP5 : Rat := ((708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625 : Rat) / 799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801)
def q11EdgeS004G017082P02LogP6 : Rat := ((10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625 : Rat) / 764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561)
theorem q11EdgeS004G017082P02LogH6_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 6 0 = q11EdgeS004G017082P02LogH6 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P02LogH5_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 5 1 = q11EdgeS004G017082P02LogH5 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14793219467146222364025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956257602840519601808761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH6)) = q11EdgeS004G017082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 5 0 q11EdgeS004G017082P02LogH6 q11EdgeS004G017082P02LogH5 q11EdgeS004G017082P02LogH6_exact hBridge32
theorem q11EdgeS004G017082P02LogH4_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 4 2 = q11EdgeS004G017082P02LogH4 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH4 = N3.frac (10651972606450031621172596) (94669502681211440579067339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10518833631245715619896371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14793219467146222364025 : Int) * (1 : Int) * (10518833631245715619896371 : Int) = (14793219467146222364025 : Int) * 956257602840519601808761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH5) = N3.frac (14793219467146222364025) (10518833631245715619896371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10518833631245715619896371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94669502681211440579067339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10518833631245715619896371 + (14793219467146222364025 : Int) * 9) * (94669502681211440579067339 : Int) = (10651972606450031621172596 : Int) * 9 * 10518833631245715619896371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH5)) = N3.frac (10651972606450031621172596) (94669502681211440579067339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94669502681211440579067339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94669502681211440579067339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10651972606450031621172596 : Int) * 94669502681211440579067339 = (10651972606450031621172596 : Int) * 94669502681211440579067339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH5)) = q11EdgeS004G017082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 4 1 q11EdgeS004G017082P02LogH5 q11EdgeS004G017082P02LogH4 q11EdgeS004G017082P02LogH5_exact hBridge32
theorem q11EdgeS004G017082P02LogH3_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 3 3 = q11EdgeS004G017082P02LogH3 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH3 = N3.frac (10181274497301789953249964627386542663131831441031) (70411002430252863026783097572379165373116859344317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P02LogH4 = N3.frac (10651972606450031621172596) (94669502681211440579067339) := rfl
  have hInt19 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94669502681211440579067339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10058714632893266146683299653197023624730979906331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14793219467146222364025 : Int) * (10651972606450031621172596 : Int) * (10058714632893266146683299653197023624730979906331 : Int) = (17508552058360543795237853455645576914407362100 : Int) * 956257602840519601808761 * 94669502681211440579067339 := rfl
  have hBridge23 : ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH4) = N3.frac (17508552058360543795237853455645576914407362100) (10058714632893266146683299653197023624730979906331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10058714632893266146683299653197023624730979906331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70411002430252863026783097572379165373116859344317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10058714632893266146683299653197023624730979906331 + (17508552058360543795237853455645576914407362100 : Int) * 7) * (70411002430252863026783097572379165373116859344317 : Int) = (10181274497301789953249964627386542663131831441031 : Int) * 7 * 10058714632893266146683299653197023624730979906331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH4)) = N3.frac (10181274497301789953249964627386542663131831441031) (70411002430252863026783097572379165373116859344317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70411002430252863026783097572379165373116859344317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70411002430252863026783097572379165373116859344317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10181274497301789953249964627386542663131831441031 : Int) * 70411002430252863026783097572379165373116859344317 = (10181274497301789953249964627386542663131831441031 : Int) * 70411002430252863026783097572379165373116859344317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH4)) = q11EdgeS004G017082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 3 2 q11EdgeS004G017082P02LogH4 q11EdgeS004G017082P02LogH3 q11EdgeS004G017082P02LogH4_exact hBridge32
theorem q11EdgeS004G017082P02LogH2_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 2 4 = q11EdgeS004G017082P02LogH2 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH2 = N3.frac (68084125538020823817938632694837160395530652261160497193389872613702710112) (336655281987758013886289530777842196769712463291140058283099053688430806185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P02LogH3 = N3.frac (10181274497301789953249964627386542663131831441031) (70411002430252863026783097572379165373116859344317) := rfl
  have hInt19 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70411002430252863026783097572379165373116859344317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67331056397551602777257906155568439353942492658228011656619810737686161237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14793219467146222364025 : Int) * (10181274497301789953249964627386542663131831441031 : Int) * (67331056397551602777257906155568439353942492658228011656619810737686161237 : Int) = (150613828093844208136145307853744208317631920586497107354012375203309775 : Int) * 956257602840519601808761 * 70411002430252863026783097572379165373116859344317 := rfl
  have hBridge23 : ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH3) = N3.frac (150613828093844208136145307853744208317631920586497107354012375203309775) (67331056397551602777257906155568439353942492658228011656619810737686161237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67331056397551602777257906155568439353942492658228011656619810737686161237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336655281987758013886289530777842196769712463291140058283099053688430806185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67331056397551602777257906155568439353942492658228011656619810737686161237 + (150613828093844208136145307853744208317631920586497107354012375203309775 : Int) * 5) * (336655281987758013886289530777842196769712463291140058283099053688430806185 : Int) = (68084125538020823817938632694837160395530652261160497193389872613702710112 : Int) * 5 * 67331056397551602777257906155568439353942492658228011656619810737686161237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH3)) = N3.frac (68084125538020823817938632694837160395530652261160497193389872613702710112) (336655281987758013886289530777842196769712463291140058283099053688430806185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336655281987758013886289530777842196769712463291140058283099053688430806185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336655281987758013886289530777842196769712463291140058283099053688430806185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68084125538020823817938632694837160395530652261160497193389872613702710112 : Int) * 336655281987758013886289530777842196769712463291140058283099053688430806185 = (68084125538020823817938632694837160395530652261160497193389872613702710112 : Int) * 336655281987758013886289530777842196769712463291140058283099053688430806185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH3)) = q11EdgeS004G017082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 2 3 q11EdgeS004G017082P02LogH3 q11EdgeS004G017082P02LogH2 q11EdgeS004G017082P02LogH3_exact hBridge32
theorem q11EdgeS004G017082P02LogH1_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 1 5 = q11EdgeS004G017082P02LogH1 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH1 = N3.frac (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837) (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P02LogH2 = N3.frac (68084125538020823817938632694837160395530652261160497193389872613702710112) (336655281987758013886289530777842196769712463291140058283099053688430806185) := rfl
  have hInt19 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336655281987758013886289530777842196769712463291140058283099053688430806185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64385834587442527055670488522256453733195187289511852282360429671120196838433956332166703885197357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14793219467146222364025 : Int) * (68084125538020823817938632694837160395530652261160497193389872613702710112 : Int) * (64385834587442527055670488522256453733195187289511852282360429671120196838433956332166703885197357 : Int) = (201436682262535384268730264974192952926636142166091926222126205371847789391313073237025182504160 : Int) * 956257602840519601808761 * 336655281987758013886289530777842196769712463291140058283099053688430806185 := rfl
  have hBridge23 : ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH2) = N3.frac (201436682262535384268730264974192952926636142166091926222126205371847789391313073237025182504160) (64385834587442527055670488522256453733195187289511852282360429671120196838433956332166703885197357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64385834587442527055670488522256453733195187289511852282360429671120196838433956332166703885197357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64385834587442527055670488522256453733195187289511852282360429671120196838433956332166703885197357 + (201436682262535384268730264974192952926636142166091926222126205371847789391313073237025182504160 : Int) * 3) * (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 : Int) = (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837 : Int) * 3 * 64385834587442527055670488522256453733195187289511852282360429671120196838433956332166703885197357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH2)) = N3.frac (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837) (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837 : Int) * 193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 = (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837 : Int) * 193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH2)) = q11EdgeS004G017082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 1 4 q11EdgeS004G017082P02LogH2 q11EdgeS004G017082P02LogH1 q11EdgeS004G017082P02LogH2_exact hBridge32
theorem q11EdgeS004G017082P02LogH0_exact : hsum (q11EdgeS004G017082P02LogY ^ 2) 0 6 = q11EdgeS004G017082P02LogH0 := by
  have hBridge1 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt2 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge6 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge8 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P02LogH0 = N3.frac (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652) (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P02LogH1 = N3.frac (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837) (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071) := rfl
  have hInt19 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14793219467146222364025 : Int) * (64990144634230133208476679317179032591975095716010128061026808287235740206607895551877779432709837 : Int) * (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) = (320471157591913937908128060301347750227557731621676817247021798443179669673068864559807341174173742735771744926004137975 : Int) * 956257602840519601808761 * 193157503762327581167011465566769361199585561868535556847081289013360590515301868996500111655592071 := rfl
  have hBridge23 : ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH1) = N3.frac (320471157591913937908128060301347750227557731621676817247021798443179669673068864559807341174173742735771744926004137975) (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 + (320471157591913937908128060301347750227557731621676817247021798443179669673068864559807341174173742735771744926004137975 : Int) * 1) * (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) = (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652 : Int) * 1 * 61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH1)) = N3.frac (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652) (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652 : Int) * 61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 = (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652 : Int) * 61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P02LogY ^ 2) * q11EdgeS004G017082P02LogH1)) = q11EdgeS004G017082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 0 5 q11EdgeS004G017082P02LogH1 q11EdgeS004G017082P02LogH0 q11EdgeS004G017082P02LogH1_exact hBridge32
theorem q11EdgeS004G017082P02LogP0_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P02LogP0 := by
  have hBridge1 : q11EdgeS004G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P02LogP1_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P02LogP1 := by
  have hBridge1 : q11EdgeS004G017082P02LogP1 = N3.frac (14793219467146222364025) (956257602840519601808761) := rfl
  have hBridge2 : q11EdgeS004G017082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt4 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge8 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge10 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14793219467146222364025 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 1 * 956257602840519601808761 := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogP0 * (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14793219467146222364025 : Int) * 956257602840519601808761 = (14793219467146222364025 : Int) * 956257602840519601808761 := rfl
  have hBridge19 : (q11EdgeS004G017082P02LogP0 * (q11EdgeS004G017082P02LogY ^ 2)) = q11EdgeS004G017082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 0 q11EdgeS004G017082P02LogP0 q11EdgeS004G017082P02LogP1 q11EdgeS004G017082P02LogP0_exact hBridge19
theorem q11EdgeS004G017082P02LogP2_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P02LogP2 := by
  have hBridge1 : q11EdgeS004G017082P02LogP2 = N3.frac (218839342203153963133032161929091059614200625) (914428602990296922425754513927002147702816355121) := rfl
  have hBridge2 : q11EdgeS004G017082P02LogP1 = N3.frac (14793219467146222364025) (956257602840519601808761) := rfl
  have hBridge3 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt4 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge8 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge10 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge9.trans hBridge8
  have hInt11 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914428602990296922425754513927002147702816355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14793219467146222364025 : Int) * (14793219467146222364025 : Int) * (914428602990296922425754513927002147702816355121 : Int) = (218839342203153963133032161929091059614200625 : Int) * 956257602840519601808761 * 956257602840519601808761 := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogP1 * (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (218839342203153963133032161929091059614200625) (914428602990296922425754513927002147702816355121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914428602990296922425754513927002147702816355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914428602990296922425754513927002147702816355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218839342203153963133032161929091059614200625 : Int) * 914428602990296922425754513927002147702816355121 = (218839342203153963133032161929091059614200625 : Int) * 914428602990296922425754513927002147702816355121 := rfl
  have hBridge19 : (q11EdgeS004G017082P02LogP1 * (q11EdgeS004G017082P02LogY ^ 2)) = q11EdgeS004G017082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 1 q11EdgeS004G017082P02LogP1 q11EdgeS004G017082P02LogP2 q11EdgeS004G017082P02LogP1_exact hBridge19
theorem q11EdgeS004G017082P02LogP3_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P02LogP3 := by
  have hBridge1 : q11EdgeS004G017082P02LogP3 = N3.frac (3237338417257171082176392812886885794984078494549847494848132515625) (874429303864306529574778002020369342258993411145818333202854684905015081) := rfl
  have hBridge2 : q11EdgeS004G017082P02LogP2 = N3.frac (218839342203153963133032161929091059614200625) (914428602990296922425754513927002147702816355121) := rfl
  have hBridge3 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt4 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge8 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge10 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge9.trans hBridge8
  have hInt11 : (914428602990296922425754513927002147702816355121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (874429303864306529574778002020369342258993411145818333202854684905015081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218839342203153963133032161929091059614200625 : Int) * (14793219467146222364025 : Int) * (874429303864306529574778002020369342258993411145818333202854684905015081 : Int) = (3237338417257171082176392812886885794984078494549847494848132515625 : Int) * 914428602990296922425754513927002147702816355121 * 956257602840519601808761 := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogP2 * (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (3237338417257171082176392812886885794984078494549847494848132515625) (874429303864306529574778002020369342258993411145818333202854684905015081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874429303864306529574778002020369342258993411145818333202854684905015081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (874429303864306529574778002020369342258993411145818333202854684905015081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3237338417257171082176392812886885794984078494549847494848132515625 : Int) * 874429303864306529574778002020369342258993411145818333202854684905015081 = (3237338417257171082176392812886885794984078494549847494848132515625 : Int) * 874429303864306529574778002020369342258993411145818333202854684905015081 := rfl
  have hBridge19 : (q11EdgeS004G017082P02LogP2 * (q11EdgeS004G017082P02LogY ^ 2)) = q11EdgeS004G017082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 2 q11EdgeS004G017082P02LogP2 q11EdgeS004G017082P02LogP3 q11EdgeS004G017082P02LogP2_exact hBridge19
theorem q11EdgeS004G017082P02LogP4_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P02LogP4 := by
  have hBridge1 : q11EdgeS004G017082P02LogP4 = N3.frac (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625) (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641) := rfl
  have hBridge2 : q11EdgeS004G017082P02LogP3 = N3.frac (3237338417257171082176392812886885794984078494549847494848132515625) (874429303864306529574778002020369342258993411145818333202854684905015081) := rfl
  have hBridge3 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt4 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge8 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge10 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge9.trans hBridge8
  have hInt11 : (874429303864306529574778002020369342258993411145818333202854684905015081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3237338417257171082176392812886885794984078494549847494848132515625 : Int) * (14793219467146222364025 : Int) * (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 : Int) = (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625 : Int) * 874429303864306529574778002020369342258993411145818333202854684905015081 * 956257602840519601808761 := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogP3 * (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625) (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625 : Int) * 836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 = (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625 : Int) * 836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 := rfl
  have hBridge19 : (q11EdgeS004G017082P02LogP3 * (q11EdgeS004G017082P02LogY ^ 2)) = q11EdgeS004G017082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 3 q11EdgeS004G017082P02LogP3 q11EdgeS004G017082P02LogP4 q11EdgeS004G017082P02LogP3_exact hBridge19
theorem q11EdgeS004G017082P02LogP5_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P02LogP5 := by
  have hBridge1 : q11EdgeS004G017082P02LogP5 = N3.frac (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625) (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801) := rfl
  have hBridge2 : q11EdgeS004G017082P02LogP4 = N3.frac (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625) (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641) := rfl
  have hBridge3 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt4 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge8 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge10 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge9.trans hBridge8
  have hInt11 : (836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47890657695909123274721566299456867110511580866493620807377817917639349616666157750390625 : Int) * (14793219467146222364025 : Int) * (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 : Int) = (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625 : Int) * 836179669966786065658058292496837061470067367396257821848836748975586971927713718599567582924641 * 956257602840519601808761 := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogP4 * (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625) (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625 : Int) * 799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 = (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625 : Int) * 799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 := rfl
  have hBridge19 : (q11EdgeS004G017082P02LogP4 * (q11EdgeS004G017082P02LogY ^ 2)) = q11EdgeS004G017082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 4 q11EdgeS004G017082P02LogP4 q11EdgeS004G017082P02LogP5 q11EdgeS004G017082P02LogP4_exact hBridge19
theorem q11EdgeS004G017082P02LogP6_exact : (q11EdgeS004G017082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P02LogP6 := by
  have hBridge1 : q11EdgeS004G017082P02LogP6 = N3.frac (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625) (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561) := rfl
  have hBridge2 : q11EdgeS004G017082P02LogP5 = N3.frac (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625) (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801) := rfl
  have hBridge3 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hInt4 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge8 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge10 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge9.trans hBridge8
  have hInt11 : (799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (708457009721558893873521755162651415014009312585577433640456448390240543131748020921483923729772568054697265625 : Int) * (14793219467146222364025 : Int) * (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 : Int) = (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625 : Int) * 799603166746415666034253587980518824677952878891666424253528023501148973137421416214250125687217847711540544321956579801 * 956257602840519601808761 := rfl
  have hBridge15 : (q11EdgeS004G017082P02LogP5 * (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625) (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625 : Int) * 764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 = (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625 : Int) * 764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 := rfl
  have hBridge19 : (q11EdgeS004G017082P02LogP5 * (q11EdgeS004G017082P02LogY ^ 2)) = q11EdgeS004G017082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02LogY ^ 2) 5 q11EdgeS004G017082P02LogP5 q11EdgeS004G017082P02LogP6 q11EdgeS004G017082P02LogP5_exact hBridge19
def q11EdgeS004G017082P02LogPositive : QI := ⟨((1249312815897 : Rat) / 1099511627776), ((1249312815907 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P02LogPositive_exact : logPos q11EdgeS004G017082P02LogArgument q11EdgeS004G017082P02LogK = q11EdgeS004G017082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P02LogArgument q11EdgeS004G017082P02LogK q11EdgeS004G017082P02LogDown q11EdgeS004G017082P02LogUp q11EdgeS004G017082P02LogY q11EdgeS004G017082P02LogH0 q11EdgeS004G017082P02LogP6 q11EdgeS004G017082P02LogPositive
    q11EdgeS004G017082P02LogDown_exact q11EdgeS004G017082P02LogUp_exact q11EdgeS004G017082P02LogY_exact q11EdgeS004G017082P02LogH0_exact q11EdgeS004G017082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P02LogDown = N3.frac (428128434293) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082P02LogUp = N3.frac (856256868587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P02LogY = N3.frac (-121627379595) (977884248181) := rfl
  have hBridge7 : q11EdgeS004G017082P02LogH0 = N3.frac (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652) (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677) := rfl
  have hBridge8 : q11EdgeS004G017082P02LogP6 = N3.frac (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625) (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (428128434293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428128434292 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (977884248181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977884248180 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-121627379595 : Int) * 1 < (0 : Int) * 977884248181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121627379594 rfl
  have hBridge16 : q11EdgeS004G017082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082P02LogY) = N3.frac (121627379595) (977884248181) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-121627379595) (977884248181))
  have hInt18 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-121627379595 : Int) * (61889914997065920222545654334801297250429929406279991484768679608031650601254517913057067019089948016524393657716660782652 : Int) * (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) = (-7527508184450419990145547176996534599576470800846669501171327855453001378453193233420119097228208218854629759984314801967464594785940 : Int) * 977884248181 * 61569443839474006284637526274499949500202371674658314667521657809588470931581449048497259677915774273788621912790656644677 := rfl
  have hBridge22 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0) = N3.frac (-7527508184450419990145547176996534599576470800846669501171327855453001378453193233420119097228208218854629759984314801967464594785940) (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7527508184450419990145547176996534599576470800846669501171327855453001378453193233420119097228208218854629759984314801967464594785940 : Int) * (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) = (-15055016368900839980291094353993069199152941601693339002342655710906002756906386466840238194456416437709259519968629603934929189571880 : Int) * 1 * 60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) = N3.frac (-15055016368900839980291094353993069199152941601693339002342655710906002756906386466840238194456416437709259519968629603934929189571880) (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (747716315171901274093690185055997581225233893878931188589672703504265923003241602343886591580050193819975407471793893254986166303395061491093443676767145541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121627379595 : Int) * (10480360027849165537208337812790593104312488778950612014945529328558787319232904346789543431696569339468130050811972951560390869140625 : Int) * (747716315171901274093690185055997581225233893878931188589672703504265923003241602343886591580050193819975407471793893254986166303395061491093443676767145541 : Int) = (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * 977884248181 * 764626607456615722215869806438404912582130686597955645068783981216983487398364955690320655006708069259912290698591730090472899362031104837436561 := rfl
  have hBridge32 : ((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) = N3.frac (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875) (747716315171901274093690185055997581225233893878931188589672703504265923003241602343886591580050193819975407471793893254986166303395061491093443676767145541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (977884248181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-121627379595 : Int) * (-121627379595 : Int) * (956257602840519601808761 : Int) = (14793219467146222364025 : Int) * 977884248181 * 977884248181 := rfl
  have hBridge37 : (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) = N3.frac (14793219467146222364025) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082P02LogY ^ 2) = (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogY) := pow_two q11EdgeS004G017082P02LogY
  have hBridge39 : (q11EdgeS004G017082P02LogY ^ 2) = N3.frac (14793219467146222364025) (956257602840519601808761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 956257602840519601808761 - (14793219467146222364025 : Int) * 1) * (956257602840519601808761 : Int) = (941464383373373379444736 : Int) * 1 * 956257602840519601808761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2)) = N3.frac (941464383373373379444736) (956257602840519601808761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (747716315171901274093690185055997581225233893878931188589672703504265923003241602343886591580050193819975407471793893254986166303395061491093443676767145541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956257602840519601808761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (736149210746642616415640569309713936994132513017586609357738334148179543901639583746788322039478362151710735152786161034485877668333704155199951680114262016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (941464383373373379444736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * 956257602840519601808761 * (736149210746642616415640569309713936994132513017586609357738334148179543901639583746788322039478362151710735152786161034485877668333704155199951680114262016 : Int) = (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * 747716315171901274093690185055997581225233893878931188589672703504265923003241602343886591580050193819975407471793893254986166303395061491093443676767145541 * (941464383373373379444736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))) = N3.frac (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875) (736149210746642616415640569309713936994132513017586609357738334148179543901639583746788322039478362151710735152786161034485877668333704155199951680114262016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (736149210746642616415640569309713936994132513017586609357738334148179543901639583746788322039478362151710735152786161034485877668333704155199951680114262016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * (368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 : Int) = (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * 1 * 736149210746642616415640569309713936994132513017586609357738334148179543901639583746788322039478362151710735152786161034485877668333704155199951680114262016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2)))) = N3.frac (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875) (368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G017082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G017082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((856256868587 : Int) * 549755813888 - (428128434293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G017082P02LogUp - q11EdgeS004G017082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (856256868586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428128434293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (856256868586 : Int) = (1 : Int) * 1099511627776 * (428128434293 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082P02LogUp - q11EdgeS004G017082P02LogDown) / q11EdgeS004G017082P02LogDown) = N3.frac (1) (856256868586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15055016368900839980291094353993069199152941601693339002342655710906002756906386466840238194456416437709259519968629603934929189571880 : Int) * 368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 - (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * 60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537) * (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 : Int) = (-1012411550187112545964166527909887747446578209776839629976294120803250064061224994290629910142962413465746201717486595133173060100965154680299288382555988745 : Int) * 60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 * 368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) = N3.frac (-1012411550187112545964166527909887747446578209776839629976294120803250064061224994290629910142962413465746201717486595133173060100965154680299288382555988745) (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1930628137162463374274264875032151533826698694990504432424335879237645860414036612800281415566030021588520547552263205380283511722486196924972407455744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1012411550187112545964166527909887747446578209776839629976294120803250064061224994290629910142962413465746201717486595133173060100965154680299288382555988745 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088) * (1930628137162463374274264875032151533826698694990504432424335879237645860414036612800281415566030021588520547552263205380283511722486196924972407455744000000000000000000000 : Int) = (2193663453444478507952731457508792856976343416073538211628445934939433817651810302388401259233194255210818567669714218412773914395317444972407493652654186656075471704054371 : Int) * 4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogK : Rat) * L2.lo)) = N3.frac (2193663453444478507952731457508792856976343416073538211628445934939433817651810302388401259233194255210818567669714218412773914395317444972407493652654186656075471704054371) (1930628137162463374274264875032151533826698694990504432424335879237645860414036612800281415566030021588520547552263205380283511722486196924972407455744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15055016368900839980291094353993069199152941601693339002342655710906002756906386466840238194456416437709259519968629603934929189571880 : Int) * 368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 + (1274698727399475228198030599755273513743404504216604133299347708892825099549212901201297318543697593910728669094934472150308207807538768310546875 : Int) * 60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537) * (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 : Int) = (-1012411550159069173961378072889531074251962192474484730883528829870664414465582842100547226316533872457784854651450564413084501713658374108533435479723957495 : Int) * 60207789299886340686144836471039016948727862932426375968709941325664169149934897992156300587977393134764287793701353420621280200582537 * 368074605373321308207820284654856968497066256508793304678869167074089771950819791873394161019739181075855367576393080517242938834166852077599975840057131008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) = N3.frac (-1012411550159069173961378072889531074251962192474484730883528829870664414465582842100547226316533872457784854651450564413084501713658374108533435479723957495) (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (856256868586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (578402951300933484326574733029060950495389831656675193066794405402141070208431101515333681602447284547772720477189126527096046739405053264799962034375491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1012411550159069173961378072889531074251962192474484730883528829870664414465582842100547226316533872457784854651450564413084501713658374108533435479723957495 : Int) * 856256868586 + (1 : Int) * 4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088) * (578402951300933484326574733029060950495389831656675193066794405402141070208431101515333681602447284547772720477189126527096046739405053264799962034375491584 : Int) = (-144630221450620094602463066883610447282133686261586567419021690620966009858044748239400996393221325778258026486726674820174052257262200695111230527304343441 : Int) * 4048820659106534390286023131203426653467728821596726351467560837814987491459017710607335771217130991834409043340323885689672327175835372853599734240628441088 * 856256868586 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogUp - q11EdgeS004G017082P02LogDown) / q11EdgeS004G017082P02LogDown)) = N3.frac (-144630221450620094602463066883610447282133686261586567419021690620966009858044748239400996393221325778258026486726674820174052257262200695111230527304343441) (578402951300933484326574733029060950495389831656675193066794405402141070208431101515333681602447284547772720477189126527096046739405053264799962034375491584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (578402951300933484326574733029060950495389831656675193066794405402141070208431101515333681602447284547772720477189126527096046739405053264799962034375491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (275804019594637624896323553576021647689528384998643490346333697033949408630576658971468773652290003084074363936037600768611930246069456703567486779392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-144630221450620094602463066883610447282133686261586567419021690620966009858044748239400996393221325778258026486726674820174052257262200695111230527304343441 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 578402951300933484326574733029060950495389831656675193066794405402141070208431101515333681602447284547772720477189126527096046739405053264799962034375491584) * (275804019594637624896323553576021647689528384998643490346333697033949408630576658971468773652290003084074363936037600768611930246069456703567486779392000000000000000000000 : Int) = (313380493351443622838777091341039633263578891748264402590008898697565961382319324872486481528741493711678182648148580683872301408820776799384140251325081979061480052374587 : Int) * 578402951300933484326574733029060950495389831656675193066794405402141070208431101515333681602447284547772720477189126527096046739405053264799962034375491584 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogUp - q11EdgeS004G017082P02LogDown) / q11EdgeS004G017082P02LogDown)) + ((q11EdgeS004G017082P02LogK : Rat) * L2.hi)) = N3.frac (313380493351443622838777091341039633263578891748264402590008898697565961382319324872486481528741493711678182648148580683872301408820776799384140251325081979061480052374587) (275804019594637624896323553576021647689528384998643490346333697033949408630576658971468773652290003084074363936037600768611930246069456703567486779392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1930628137162463374274264875032151533826698694990504432424335879237645860414036612800281415566030021588520547552263205380283511722486196924972407455744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1249312815897 : Int) * 1930628137162463374274264875032151533826698694990504432424335879237645860414036612800281415566030021588520547552263205380283511722486196924972407455744000000000000000000000 ≤ (2193663453444478507952731457508792856976343416073538211628445934939433817651810302388401259233194255210818567669714218412773914395317444972407493652654186656075471704054371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043488834845446304837770871420312293434221438821753949954381295038424530262399366903350710864787071170051534815402934047723179809329954047418665880512173231849997017808896 rfl
  have hInt115 : (2193663453444478507952731457508792856976343416073538211628445934939433817651810302388401259233194255210818567669714218412773914395317444972407493652654186656075471704054371 : Int) * 1099511627776 < ((1249312815897 : Int)+1) * 1930628137162463374274264875032151533826698694990504432424335879237645860414036612800281415566030021588520547552263205380283511722486196924972407455744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 887139302317017069436494003611839240392477256168750482469954584199221330151637245896930704701242950418469012736860271332560331913156242877553741575231826768150002982191103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogK : Rat) * L2.lo))) = N3.frac (1249312815897) 1099511627776 := root129_rdn_cert (1249312815897 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (275804019594637624896323553576021647689528384998643490346333697033949408630576658971468773652290003084074363936037600768611930246069456703567486779392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1249312815907 : Int)-1) * 275804019594637624896323553576021647689528384998643490346333697033949408630576658971468773652290003084074363936037600768611930246069456703567486779392000000000000000000000 < (313380493351443622838777091341039633263578891748264402590008898697565961382319324872486481528741493711678182648148580683872301408820776799384140251325081979061480052374587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121391570076659688673061205949137029756500799802396336667020751995090844525863617930552801342578551694295532297704878268745900546186217783076097125379481166135886465728511 rfl
  have hInt119 : (313380493351443622838777091341039633263578891748264402590008898697565961382319324872486481528741493711678182648148580683872301408820776799384140251325081979061480052374587 : Int) * 1099511627776 ≤ (1249312815907 : Int) * 275804019594637624896323553576021647689528384998643490346333697033949408630576658971468773652290003084074363936037600768611930246069456703567486779392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154412449517977936223262347626884617933027585196247153679312945038858564104713041040915972309711451389778831638332722499866029699883238920491389654012518833864113534271488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogUp - q11EdgeS004G017082P02LogDown) / q11EdgeS004G017082P02LogDown)) + ((q11EdgeS004G017082P02LogK : Rat) * L2.hi))) = N3.frac (1249312815907) 1099511627776 := root129_rup_cert (1249312815907 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082P02LogPositive.lo = N3.frac (1249312815897) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G017082P02LogPositive.hi = N3.frac (1249312815907) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1249312815897 : Int) * 1099511627776 = (1249312815897 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogK : Rat) * L2.lo))) = q11EdgeS004G017082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1249312815907 : Int) * 1099511627776 = (1249312815907 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082P02LogY * q11EdgeS004G017082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P02LogY) * q11EdgeS004G017082P02LogP6) / ((1 : Rat) - (q11EdgeS004G017082P02LogY ^ 2))))) + ((q11EdgeS004G017082P02LogUp - q11EdgeS004G017082P02LogDown) / q11EdgeS004G017082P02LogDown)) + ((q11EdgeS004G017082P02LogK : Rat) * L2.hi))) = q11EdgeS004G017082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082P02LogValue : QI := ⟨((1249312815897 : Rat) / 1099511627776), ((1249312815907 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P02LogValue_exact : logI q11EdgeS004G017082P02LogArgument = q11EdgeS004G017082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P02LogArgument q11EdgeS004G017082P02LogK q11EdgeS004G017082P02LogPositive q11EdgeS004G017082P02LogValue q11EdgeS004G017082P02LogK_exact q11EdgeS004G017082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P02LogArgument = N3.frac (392288645433592730994426439131678054063721) (125933567052956615109128606695368025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125933567052956615109128606695368025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125933567052956615109128606695368024999999 rfl
  have hInt7 : (0 : Int) * 125933567052956615109128606695368025000000 < (392288645433592730994426439131678054063721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392288645433592730994426439131678054063720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P02LogPositive.lo = N3.frac (1249312815897) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G017082P02LogPositive.hi = N3.frac (1249312815907) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082P02LogValue.lo = N3.frac (1249312815897) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G017082P02LogValue.hi = N3.frac (1249312815907) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1249312815897 : Int) * 1099511627776 = (1249312815897 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G017082P02LogPositive.lo = q11EdgeS004G017082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1249312815907 : Int) * 1099511627776 = (1249312815907 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082P02LogPositive.hi = q11EdgeS004G017082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P02AtanMagnitude : Rat := ((568200247167583230061 : Rat) / 263509249462500000000)
def q11EdgeS004G017082P02AtanReduced : Rat := ((263509249462500000000 : Rat) / 568200247167583230061)
def q11EdgeS004G017082P02AtanRatio : Rat := ((-41181748242583230061 : Rat) / 1399909743797666460122)
def q11EdgeS004G017082P02AtanDown : Rat := ((-8086201851 : Rat) / 274877906944)
def q11EdgeS004G017082P02AtanUp : Rat := ((-32344807403 : Rat) / 1099511627776)
def q11EdgeS004G017082P02AtanIndex : Nat := 2
theorem q11EdgeS004G017082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P02AtanArgument = q11EdgeS004G017082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P02AtanArgument = N3.frac (568200247167583230061) (263509249462500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (0 : Int) * 263509249462500000000 ≤ (568200247167583230061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568200247167583230061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P02AtanMagnitude = N3.frac (568200247167583230061) (263509249462500000000) := rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (568200247167583230061 : Int) * 263509249462500000000 = (568200247167583230061 : Int) * 263509249462500000000 := rfl
  have hBridge11 : q11EdgeS004G017082P02AtanArgument = q11EdgeS004G017082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P02AtanMagnitude = q11EdgeS004G017082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P02AtanMagnitude = N3.frac (568200247167583230061) (263509249462500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt5 : (1 : Int) * 263509249462500000000 < (568200247167583230061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304690997705083230060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (263509249462500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 263509249462500000000 * (568200247167583230061 : Int) = (263509249462500000000 : Int) * 1 * (568200247167583230061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P02AtanMagnitude) = N3.frac (263509249462500000000) (568200247167583230061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P02AtanReduced = N3.frac (263509249462500000000) (568200247167583230061) := rfl
  have hInt14 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263509249462500000000 : Int) * 568200247167583230061 = (263509249462500000000 : Int) * 568200247167583230061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P02AtanMagnitude) = q11EdgeS004G017082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P02AtanIndex_exact : atIdx q11EdgeS004G017082P02AtanReduced = q11EdgeS004G017082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P02AtanReduced = N3.frac (263509249462500000000) (568200247167583230061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (568200247167583230061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568200247167583230060 rfl
  have hInt12 : (1 : Int) * 568200247167583230061 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1539873748532416769939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (568200247167583230061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568200247167583230060 rfl
  have hInt24 : (3 : Int) * 568200247167583230061 ≤ (263509249462500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403473254197250309817 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (568200247167583230061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568200247167583230060 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (263509249462500000000 : Int) * 8 < (5 : Int) * 568200247167583230061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732927240137916150304 rfl
  have hBridge37 : q11EdgeS004G017082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G017082P02AtanIndex]
theorem q11EdgeS004G017082P02AtanRatio_exact : (q11EdgeS004G017082P02AtanReduced - (q11EdgeS004G017082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P02AtanReduced * ((q11EdgeS004G017082P02AtanIndex : Rat) / 4)) = q11EdgeS004G017082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P02AtanReduced = N3.frac (263509249462500000000) (568200247167583230061) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G017082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G017082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1136400494335166460122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((263509249462500000000 : Int) * 2 - (1 : Int) * 568200247167583230061) * (1136400494335166460122 : Int) = (-41181748242583230061 : Int) * 568200247167583230061 * 2 := rfl
  have hBridge16 : (q11EdgeS004G017082P02AtanReduced - ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-41181748242583230061) (1136400494335166460122) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (263509249462500000000 : Int) * (1 : Int) * (568200247167583230061 : Int) = (131754624731250000000 : Int) * 568200247167583230061 * 2 := rfl
  have hBridge22 : (q11EdgeS004G017082P02AtanReduced * ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (131754624731250000000) (568200247167583230061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 568200247167583230061 + (131754624731250000000 : Int) * 1) * (568200247167583230061 : Int) = (699954871898833230061 : Int) * 1 * 568200247167583230061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P02AtanReduced * ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (699954871898833230061) (568200247167583230061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1136400494335166460122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (568200247167583230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1399909743797666460122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (699954871898833230061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-41181748242583230061 : Int) * 568200247167583230061 * (1399909743797666460122 : Int) = (-41181748242583230061 : Int) * 1136400494335166460122 * (699954871898833230061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P02AtanReduced - ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P02AtanReduced * ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-41181748242583230061) (1399909743797666460122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P02AtanRatio = N3.frac (-41181748242583230061) (1399909743797666460122) := rfl
  have hInt35 : (1399909743797666460122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1399909743797666460122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-41181748242583230061 : Int) * 1399909743797666460122 = (-41181748242583230061 : Int) * 1399909743797666460122 := rfl
  have hBridge38 : ((q11EdgeS004G017082P02AtanReduced - ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P02AtanReduced * ((q11EdgeS004G017082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P02AtanDown_exact : rdn q11EdgeS004G017082P02AtanRatio = q11EdgeS004G017082P02AtanDown := by
  have hBridge1 : q11EdgeS004G017082P02AtanRatio = N3.frac (-41181748242583230061) (1399909743797666460122) := rfl
  have hInt2 : 0 < (1399909743797666460122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-32344807404 : Int) * 1399909743797666460122 ≤ (-41181748242583230061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1254390593746530568952 rfl
  have hInt4 : (-41181748242583230061 : Int) * 1099511627776 < ((-32344807404 : Int)+1) * 1399909743797666460122 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145519150051135891169 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P02AtanRatio) = N3.frac (-32344807404) 1099511627776 := root129_rdn_cert (-32344807404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32344807404 : Int) * 274877906944 = (-8086201851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P02AtanRatio) = q11EdgeS004G017082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P02AtanUp_exact : rup q11EdgeS004G017082P02AtanRatio = q11EdgeS004G017082P02AtanUp := by
  have hBridge1 : q11EdgeS004G017082P02AtanRatio = N3.frac (-41181748242583230061) (1399909743797666460122) := rfl
  have hInt2 : 0 < (1399909743797666460122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-32344807403 : Int)-1) * 1399909743797666460122 < (-41181748242583230061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254390593746530568951 rfl
  have hInt4 : (-41181748242583230061 : Int) * 1099511627776 ≤ (-32344807403 : Int) * 1399909743797666460122 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145519150051135891170 rfl
  have hBridge5 : (rup q11EdgeS004G017082P02AtanRatio) = N3.frac (-32344807403) 1099511627776 := root129_rup_cert (-32344807403 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P02AtanUp = N3.frac (-32344807403) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32344807403 : Int) * 1099511627776 = (-32344807403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P02AtanRatio) = q11EdgeS004G017082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P02AtanH0 : Rat := ((135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811 : Rat) / (55 * 2 ^ 380))
def q11EdgeS004G017082P02AtanH1 : Rat := ((1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207 : Rat) / (165 * 2 ^ 304))
def q11EdgeS004G017082P02AtanH2 : Rat := ((4742019578842583974208343634465953272356245130821349519175771415892691 : Rat) / (55 * 2 ^ 228))
def q11EdgeS004G017082P02AtanH3 : Rat := ((62756659886880063780429507549567855375293516055 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G017082P02AtanH4 : Rat := ((830548021041681515174687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G017082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P02AtanP1 : Rat := ((65386660375115826201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G017082P02AtanP2 : Rat := ((4275415355010742117559640386458838092401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G017082P02AtanP3 : Rat := ((279555131780642654435848490330185423801826754369491894798601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G017082P02AtanP4 : Rat := ((18279176457861630053719518666178166045752017905811054356330131008610188613944801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G017082P02AtanP5 : Rat := ((1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G017082P02AtanP6 : Rat := ((78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G017082P02AtanH6_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 6 0 = q11EdgeS004G017082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P02AtanH5_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 5 1 = q11EdgeS004G017082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-65386660375115826201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH6)) = q11EdgeS004G017082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P02AtanDown ^ 2) 5 0 q11EdgeS004G017082P02AtanH6 q11EdgeS004G017082P02AtanH5 q11EdgeS004G017082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed5af21af16254e5 : q11EdgeS004G017082P02AtanH4 = N3.frac (830548021041681515174687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanH4_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 4 2 = q11EdgeS004G017082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH4 = N3.frac (830548021041681515174687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ed5af21af16254e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-65386660375115826201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-65386660375115826201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH5) = N3.frac (-65386660375115826201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-65386660375115826201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830548021041681515174687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH5)) = N3.frac (830548021041681515174687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830548021041681515174687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830548021041681515174687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH5)) = q11EdgeS004G017082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P02AtanDown ^ 2) 4 1 q11EdgeS004G017082P02AtanH5 q11EdgeS004G017082P02AtanH4 q11EdgeS004G017082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a2eb3ee36e988cda : q11EdgeS004G017082P02AtanH3 = N3.frac (62756659886880063780429507549567855375293516055) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanH3_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 3 3 = q11EdgeS004G017082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH3 = N3.frac (62756659886880063780429507549567855375293516055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a2eb3ee36e988cda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P02AtanH4 = N3.frac (830548021041681515174687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ed5af21af16254e5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-65386660375115826201 : Int) * (830548021041681515174687 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-6034084597452998019296443744275803649619343 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH4) = N3.frac (-6034084597452998019296443744275803649619343) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-6034084597452998019296443744275803649619343 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62756659886880063780429507549567855375293516055 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH4)) = N3.frac (62756659886880063780429507549567855375293516055) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62756659886880063780429507549567855375293516055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62756659886880063780429507549567855375293516055 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH4)) = q11EdgeS004G017082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P02AtanDown ^ 2) 3 2 q11EdgeS004G017082P02AtanH4 q11EdgeS004G017082P02AtanH3 q11EdgeS004G017082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d0ebdff5073b3c2 : q11EdgeS004G017082P02AtanH2 = N3.frac (4742019578842583974208343634465953272356245130821349519175771415892691) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanH2_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 2 4 = q11EdgeS004G017082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH2 = N3.frac (4742019578842583974208343634465953272356245130821349519175771415892691) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d0ebdff5073b3c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P02AtanH3 = N3.frac (62756659886880063780429507549567855375293516055) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a2eb3ee36e988cda
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-65386660375115826201 : Int) * (62756659886880063780429507549567855375293516055 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-586206915185725930610204169900345240778457509158247499692797593865 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH3) = N3.frac (-586206915185725930610204169900345240778457509158247499692797593865) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-586206915185725930610204169900345240778457509158247499692797593865 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4742019578842583974208343634465953272356245130821349519175771415892691 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH3)) = N3.frac (4742019578842583974208343634465953272356245130821349519175771415892691) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4742019578842583974208343634465953272356245130821349519175771415892691 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4742019578842583974208343634465953272356245130821349519175771415892691 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH3)) = q11EdgeS004G017082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P02AtanDown ^ 2) 2 3 q11EdgeS004G017082P02AtanH3 q11EdgeS004G017082P02AtanH2 q11EdgeS004G017082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f30777f56e44992 : q11EdgeS004G017082P02AtanH1 = N3.frac (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanH1_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 1 5 = q11EdgeS004G017082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH1 = N3.frac (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4f30777f56e44992
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P02AtanH2 = N3.frac (4742019578842583974208343634465953272356245130821349519175771415892691) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d0ebdff5073b3c2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-65386660375115826201 : Int) * (4742019578842583974208343634465953272356245130821349519175771415892691 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-310064823693929824021863681196874465545860400410643568001643500424107570116166366422196891 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH2) = N3.frac (-310064823693929824021863681196874465545860400410643568001643500424107570116166366422196891) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-310064823693929824021863681196874465545860400410643568001643500424107570116166366422196891 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH2)) = N3.frac (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH2)) = q11EdgeS004G017082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P02AtanDown ^ 2) 1 4 q11EdgeS004G017082P02AtanH2 q11EdgeS004G017082P02AtanH1 q11EdgeS004G017082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad9544f6fd14b6af : q11EdgeS004G017082P02AtanH0 = N3.frac (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanH0_exact : hsum (-q11EdgeS004G017082P02AtanDown ^ 2) 0 6 = q11EdgeS004G017082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge8 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (-65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P02AtanH0 = N3.frac (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ad9544f6fd14b6af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P02AtanH1 = N3.frac (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4f30777f56e44992
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-65386660375115826201 : Int) * (1791661464703265966444166614756662158328654605224791969855798664930583221081387802342123100207 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-39050253233245007747371847909397717704282837006584280545117562477692723901567341949541410990210076072865439707869 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH1) = N3.frac (-39050253233245007747371847909397717704282837006584280545117562477692723901567341949541410990210076072865439707869) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-39050253233245007747371847909397717704282837006584280545117562477692723901567341949541410990210076072865439707869 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH1)) = N3.frac (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P02AtanDown ^ 2)) * q11EdgeS004G017082P02AtanH1)) = q11EdgeS004G017082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P02AtanDown ^ 2) 0 5 q11EdgeS004G017082P02AtanH1 q11EdgeS004G017082P02AtanH0 q11EdgeS004G017082P02AtanH1_exact hBridge33
theorem q11EdgeS004G017082P02AtanP0_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_df71f7a597213427 : q11EdgeS004G017082P02AtanP1 = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanP1_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP1 = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_df71f7a597213427
  have hBridge2 : q11EdgeS004G017082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge10 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (65386660375115826201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02AtanP0 * (q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65386660375115826201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (65386660375115826201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P02AtanP0 * (q11EdgeS004G017082P02AtanDown ^ 2)) = q11EdgeS004G017082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02AtanDown ^ 2) 0 q11EdgeS004G017082P02AtanP0 q11EdgeS004G017082P02AtanP1 q11EdgeS004G017082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d94213485efe17e : q11EdgeS004G017082P02AtanP2 = N3.frac (4275415355010742117559640386458838092401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanP2_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP2 = N3.frac (4275415355010742117559640386458838092401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8d94213485efe17e
  have hBridge2 : q11EdgeS004G017082P02AtanP1 = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_df71f7a597213427
  have hBridge3 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge10 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65386660375115826201 : Int) * (65386660375115826201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4275415355010742117559640386458838092401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02AtanP1 * (q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (4275415355010742117559640386458838092401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4275415355010742117559640386458838092401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4275415355010742117559640386458838092401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P02AtanP1 * (q11EdgeS004G017082P02AtanDown ^ 2)) = q11EdgeS004G017082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02AtanDown ^ 2) 1 q11EdgeS004G017082P02AtanP1 q11EdgeS004G017082P02AtanP2 q11EdgeS004G017082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4c56f36e0d44b59d : q11EdgeS004G017082P02AtanP3 = N3.frac (279555131780642654435848490330185423801826754369491894798601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanP3_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP3 = N3.frac (279555131780642654435848490330185423801826754369491894798601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4c56f36e0d44b59d
  have hBridge2 : q11EdgeS004G017082P02AtanP2 = N3.frac (4275415355010742117559640386458838092401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8d94213485efe17e
  have hBridge3 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge10 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4275415355010742117559640386458838092401 : Int) * (65386660375115826201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (279555131780642654435848490330185423801826754369491894798601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02AtanP2 * (q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (279555131780642654435848490330185423801826754369491894798601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279555131780642654435848490330185423801826754369491894798601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (279555131780642654435848490330185423801826754369491894798601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P02AtanP2 * (q11EdgeS004G017082P02AtanDown ^ 2)) = q11EdgeS004G017082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02AtanDown ^ 2) 2 q11EdgeS004G017082P02AtanP2 q11EdgeS004G017082P02AtanP3 q11EdgeS004G017082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39e036f7cde92cbd : q11EdgeS004G017082P02AtanP4 = N3.frac (18279176457861630053719518666178166045752017905811054356330131008610188613944801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanP4_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP4 = N3.frac (18279176457861630053719518666178166045752017905811054356330131008610188613944801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39e036f7cde92cbd
  have hBridge2 : q11EdgeS004G017082P02AtanP3 = N3.frac (279555131780642654435848490330185423801826754369491894798601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4c56f36e0d44b59d
  have hBridge3 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge10 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279555131780642654435848490330185423801826754369491894798601 : Int) * (65386660375115826201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (18279176457861630053719518666178166045752017905811054356330131008610188613944801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02AtanP3 * (q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (18279176457861630053719518666178166045752017905811054356330131008610188613944801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18279176457861630053719518666178166045752017905811054356330131008610188613944801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (18279176457861630053719518666178166045752017905811054356330131008610188613944801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P02AtanP3 * (q11EdgeS004G017082P02AtanDown ^ 2)) = q11EdgeS004G017082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02AtanDown ^ 2) 3 q11EdgeS004G017082P02AtanP3 q11EdgeS004G017082P02AtanP4 q11EdgeS004G017082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62d1151ea1b3bb8e : q11EdgeS004G017082P02AtanP5 = N3.frac (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanP5_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP5 = N3.frac (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_62d1151ea1b3bb8e
  have hBridge2 : q11EdgeS004G017082P02AtanP4 = N3.frac (18279176457861630053719518666178166045752017905811054356330131008610188613944801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_39e036f7cde92cbd
  have hBridge3 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge10 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18279176457861630053719518666178166045752017905811054356330131008610188613944801 : Int) * (65386660375115826201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02AtanP4 * (q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P02AtanP4 * (q11EdgeS004G017082P02AtanDown ^ 2)) = q11EdgeS004G017082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02AtanDown ^ 2) 4 q11EdgeS004G017082P02AtanP4 q11EdgeS004G017082P02AtanP5 q11EdgeS004G017082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d2dd429420fbe407 : q11EdgeS004G017082P02AtanP6 = N3.frac (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanP6_exact : (q11EdgeS004G017082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P02AtanP6 = N3.frac (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2dd429420fbe407
  have hBridge2 : q11EdgeS004G017082P02AtanP5 = N3.frac (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_62d1151ea1b3bb8e
  have hBridge3 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8086201851 : Int) * (-8086201851 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (65386660375115826201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P02AtanDown ^ 2) = (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanDown) := pow_two q11EdgeS004G017082P02AtanDown
  have hBridge10 : (q11EdgeS004G017082P02AtanDown ^ 2) = N3.frac (65386660375115826201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1195214302987011110632973921726654500240595910440412798540136577889148823041260308421007056923531001 : Int) * (65386660375115826201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P02AtanP5 * (q11EdgeS004G017082P02AtanDown ^ 2)) = N3.frac (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P02AtanP5 * (q11EdgeS004G017082P02AtanDown ^ 2)) = q11EdgeS004G017082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P02AtanDown ^ 2) 5 q11EdgeS004G017082P02AtanP5 q11EdgeS004G017082P02AtanP6 q11EdgeS004G017082P02AtanP5_exact hBridge19
def q11EdgeS004G017082P02AtanSeries : QI := ⟨((-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881 : Rat) / (55 * 2 ^ 494)), ((-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS004G017082P02AtanShifted : QI := ⟨((116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143 : Rat) / (5245208740234375 * 2 ^ 494)), ((23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941 : Rat) / (1049041748046875 * 2 ^ 494))⟩
def q11EdgeS004G017082P02AtanPositive : QI := ⟨((60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011 : Rat) / (1049041748046875 * 2 ^ 494)), ((304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177 : Rat) / (5245208740234375 * 2 ^ 494))⟩
def q11EdgeS004G017082P02AtanValue : QI := ⟨((78103648181 : Rat) / 68719476736), ((624829185449 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a4e7a1c95859474b : q11EdgeS004G017082P02AtanSeries.lo = N3.frac (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b20d0823602c722 : q11EdgeS004G017082P02AtanSeries.hi = N3.frac (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanSeries_exact : atser q11EdgeS004G017082P02AtanRatio = q11EdgeS004G017082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P02AtanRatio q11EdgeS004G017082P02AtanDown q11EdgeS004G017082P02AtanUp q11EdgeS004G017082P02AtanH0 q11EdgeS004G017082P02AtanP6 q11EdgeS004G017082P02AtanSeries
    q11EdgeS004G017082P02AtanDown_exact q11EdgeS004G017082P02AtanUp_exact q11EdgeS004G017082P02AtanH0_exact q11EdgeS004G017082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P02AtanDown = N3.frac (-8086201851) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G017082P02AtanUp = N3.frac (-32344807403) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P02AtanH0 = N3.frac (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ad9544f6fd14b6af
  have hBridge7 : q11EdgeS004G017082P02AtanP6 = N3.frac (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d2dd429420fbe407
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-8086201851 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8086201850 rfl
  have hBridge11 : q11EdgeS004G017082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-8086201851 : Int) * (135405346046872777284461828496334274737257320905218388640527141014616975865620094134786998840176687439199918276971811 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (-1094914959839518184439125991125902759095152686967077929784267941288133808300599532455508873512171583137906829130298188783022161 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanH0) = N3.frac (-1094914959839518184439125991125902759095152686967077929784267941288133808300599532455508873512171583137906829130298188783022161) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G017082P02AtanDown) = N3.frac (8086201851) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8086201851) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8086201851 : Int) * (78151071704892480659405665545461999466882870334783610143229655475879190855867903105988631394313707464168428718351557201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (631945340677735302864067793293601744739269279301320218024646015227146598951101312307133920365656212171431264478095919507458579051 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) = N3.frac (631945340677735302864067793293601744739269279301320218024646015227146598951101312307133920365656212171431264478095919507458579051) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (631945340677735302864067793293601744739269279301320218024646015227146598951101312307133920365656212171431264478095919507458579051 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (48611180052133484835697522561046288056866867638563093694203539632857430688546254792856455412742785551648558806007378423650659927 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) / (13 : Rat)) = N3.frac (48611180052133484835697522561046288056866867638563093694203539632857430688546254792856455412742785551648558806007378423650659927) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt33 : ((-1094914959839518184439125991125902759095152686967077929784267941288133808300599532455508873512171583137906829130298188783022161 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (48611180052133484835697522561046288056866867638563093694203539632857430688546254792856455412742785551648558806007378423650659927 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanH0) - (((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) / (13 : Rat))) = N3.frac (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt38 : ((-1094914959839518184439125991125902759095152686967077929784267941288133808300599532455508873512171583137906829130298188783022161 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (48611180052133484835697522561046288056866867638563093694203539632857430688546254792856455412742785551648558806007378423650659927 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (-82729435327019269236580906684976407070011407494019048063278874235241461488902096837014976344684282468972803496280026667161859665381924736771993176911 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanH0) + (((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) / (13 : Rat))) = N3.frac (-82729435327019269236580906684976407070011407494019048063278874235241461488902096837014976344684282468972803496280026667161859665381924736771993176911) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-32344807403 : Int) * 274877906944 - (-8086201851 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G017082P02AtanUp - q11EdgeS004G017082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt48 : ((-82729435327019269236580906684976407070011407494019048063278874235241461488902096837014976344684282468972803496280026667161859665381924736771993176911 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 494 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791 : Int) * ((55 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanH0) + (((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P02AtanUp - q11EdgeS004G017082P02AtanDown)) = N3.frac (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G017082P02AtanSeries.lo = N3.frac (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4e7a1c95859474b
  have hBridge53 : q11EdgeS004G017082P02AtanSeries.hi = N3.frac (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b20d0823602c722
  have hInt54 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt56 : (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanH0) - (((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) / (13 : Rat))) = q11EdgeS004G017082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt60 : (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G017082P02AtanDown * q11EdgeS004G017082P02AtanH0) + (((-q11EdgeS004G017082P02AtanDown) * q11EdgeS004G017082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P02AtanUp - q11EdgeS004G017082P02AtanDown)) = q11EdgeS004G017082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_177889f52769be9b : q11EdgeS004G017082P02AtanShifted.lo = N3.frac (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86867f8af4535056 : q11EdgeS004G017082P02AtanShifted.hi = N3.frac (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanShifted_exact : atanS q11EdgeS004G017082P02AtanReduced = q11EdgeS004G017082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P02AtanReduced q11EdgeS004G017082P02AtanRatio q11EdgeS004G017082P02AtanIndex q11EdgeS004G017082P02AtanSeries q11EdgeS004G017082P02AtanShifted
    q11EdgeS004G017082P02AtanIndex_exact q11EdgeS004G017082P02AtanRatio_exact q11EdgeS004G017082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P02AtanSeries.lo = N3.frac (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a4e7a1c95859474b
  have hBridge9 : q11EdgeS004G017082P02AtanSeries.hi = N3.frac (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b20d0823602c722
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((463647609000806116214 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (-82729435327019269241928136490711090401938134975734139749534229675483401795264486196629293720424370496187013591681733077843201134042736363373565768881 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) = (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143 : Int) * 1000000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G017082P02AtanSeries.lo) = N3.frac (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt18 : ((463647609000806116215 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (-82729435324460796927060370430242787266245631533094230473659514663050615987786246542855815654576089970460355745506142591107802719055882939039269587791 : Int) * 1000000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941 : Int) * 1000000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G017082P02AtanSeries.hi) = N3.frac (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P02AtanShifted.lo = N3.frac (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_177889f52769be9b
  have hBridge21 : q11EdgeS004G017082P02AtanShifted.hi = N3.frac (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86867f8af4535056
  have hInt22 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143 : Int) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) = (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143 : Int) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G017082P02AtanSeries.lo) = q11EdgeS004G017082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt27 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt28 : (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G017082P02AtanSeries.hi) = q11EdgeS004G017082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5bb0a3ea5cd5a8f2 : q11EdgeS004G017082P02AtanPositive.lo = N3.frac (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9b586e11ab076e5 : q11EdgeS004G017082P02AtanPositive.hi = N3.frac (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G017082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P02AtanPositive_exact : atanP q11EdgeS004G017082P02AtanMagnitude = q11EdgeS004G017082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P02AtanMagnitude q11EdgeS004G017082P02AtanReduced q11EdgeS004G017082P02AtanShifted q11EdgeS004G017082P02AtanPositive
    q11EdgeS004G017082P02AtanReduced_exact q11EdgeS004G017082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P02AtanMagnitude = N3.frac (568200247167583230061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (1 : Int) * 263509249462500000000 < (568200247167583230061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304690997705083230060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P02AtanShifted.lo = N3.frac (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_177889f52769be9b
  have hBridge24 : q11EdgeS004G017082P02AtanShifted.hi = N3.frac (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86867f8af4535056
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt32 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) - (23299098377363469521659113661701820009570987040844292535157748290193460985648584119151371749603853073501732923838176205111716397201144052034709048037556379386416941 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011 : Int) * 100000000000000000000 * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P02AtanShifted.hi) = N3.frac (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) - (116495491886573352674434709761858304106002834036699878422734037569631946822493748082440600026941008024089640334659462761952802179948841659065199992830020489112794143 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) = (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P02AtanShifted.lo) = N3.frac (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P02AtanPositive.lo = N3.frac (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bb0a3ea5cd5a8f2
  have hBridge46 : q11EdgeS004G017082P02AtanPositive.hi = N3.frac (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9b586e11ab076e5
  have hInt47 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P02AtanShifted.hi) = q11EdgeS004G017082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177 : Int) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) = (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177 : Int) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P02AtanShifted.lo) = q11EdgeS004G017082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P02AtanValue_exact : atanI q11EdgeS004G017082P02AtanArgument = q11EdgeS004G017082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P02AtanArgument q11EdgeS004G017082P02AtanMagnitude q11EdgeS004G017082P02AtanPositive q11EdgeS004G017082P02AtanValue
    q11EdgeS004G017082P02AtanMagnitude_exact q11EdgeS004G017082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P02AtanArgument = N3.frac (568200247167583230061) (263509249462500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (263509249462500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263509249462499999999 rfl
  have hInt7 : (0 : Int) * 263509249462500000000 ≤ (568200247167583230061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568200247167583230061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P02AtanPositive.lo = N3.frac (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bb0a3ea5cd5a8f2
  have hBridge10 : q11EdgeS004G017082P02AtanPositive.hi = N3.frac (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177) (((5245208740234375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9b586e11ab076e5
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1249658370896 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) ≤ (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40896752863368931771873806864836914184524050576672521336600730091190149079124588123497285348086359224535589666355608258410699107808161932833526030299668987338817536 rfl
  have hInt13 : (60982062116621210405125256120313255229096406206340030615466909750436530965884202072481400454526443055387107665630749420047725719942217709302030096658191029228237011 : Int) * 1099511627776 < ((1249658370896 : Int)+1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12758300345187184704997395522233131695529980000381670318791030152370927681840133472320475798317409029773935712293568072604812974179605470868336369700331012661182463 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P02AtanPositive.lo) = N3.frac (1249658370896) 1099511627776 := root129_rdn_cert (1249658370896 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1249658370898 : Int)-1) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) < (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 204483766647372989689596982413795890272480339711328453611912856183885734481590038245598482000695959980303170915522077756917575469273380415098049384427586605497188351 rfl
  have hInt17 : (304910310583350046960828515478430974999255912258898488477390603397944367726554976881812287912734590660250006641345259570202146540234196555893883532698410739053022177 : Int) * 1099511627776 ≤ (1249658370898 : Int) * ((5245208740234375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63791499395407592694759029521554339127789813173942504665045945033919649323233569733490323731322881291244455977723803898159984940665456603411262615572413394502811648 rfl
  have hBridge18 : (rup q11EdgeS004G017082P02AtanPositive.hi) = N3.frac (1249658370898) 1099511627776 := root129_rup_cert (1249658370898 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P02AtanValue.lo = N3.frac (78103648181) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G017082P02AtanValue.hi = N3.frac (624829185449) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249658370896 : Int) * 68719476736 = (78103648181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P02AtanPositive.lo) = q11EdgeS004G017082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1249658370898 : Int) * 549755813888 = (624829185449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P02AtanPositive.hi) = q11EdgeS004G017082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P02 : EV := ⟨⟨((167620495795 : Rat) / 1099511627776), ((167620495805 : Rat) / 1099511627776)⟩, ⟨((1249312815897 : Rat) / 2199023255552), ((1249312815907 : Rat) / 2199023255552)⟩, ⟨((78103648181 : Rat) / 68719476736), ((624829185449 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G017082P02AtU_exact : edge q11EdgeS004G017082P02U q11EdgeS004G017082Y = q11EdgeS004G017082P02 := by
  refine q11Edge082_exact q11EdgeS004G017082P02U q11EdgeS004G017082Y q11EdgeS004G017082P02LogArgument q11EdgeS004G017082P02AtanArgument q11EdgeS004G017082P02LogValue q11EdgeS004G017082P02AtanValue q11EdgeS004G017082P02
    q11EdgeS004G017082P02LogArgument_exact q11EdgeS004G017082P02AtanArgument_exact q11EdgeS004G017082P02LogValue_exact q11EdgeS004G017082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P02U = N3.frac (568200247167583230061) (354871197835153445000) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (354871197835153445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354871197835153444999 rfl
  have hInt18 : (0 : Int) * 354871197835153445000 ≤ (568200247167583230061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568200247167583230061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P02LogValue.lo = N3.frac (1249312815897) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G017082P02LogValue.hi = N3.frac (1249312815907) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1249312815897 : Int) * (2199023255552 : Int) = (1249312815897 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) = N3.frac (1249312815897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1249312815907 : Int) * (2199023255552 : Int) = (1249312815907 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) = N3.frac (1249312815907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P02AtanValue.lo = N3.frac (78103648181) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G017082P02AtanValue.hi = N3.frac (624829185449) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1249312815897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-949710439655 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) - (1 : Rat)) = N3.frac (-949710439655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (568200247167583230061 : Int) * (-949710439655 : Int) * (156074003353019396650673635328000 : Int) = (-107925141309921027577007464493791 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) - (1 : Rat))) = N3.frac (-107925141309921027577007464493791) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (152416018899433004541673472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (78103648181 : Int) * (152416018899433004541673472 : Int) = (128631460702865395954453125 : Int) * 70974239567030689 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.lo) = N3.frac (128631460702865395954453125) (152416018899433004541673472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (152416018899433004541673472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-107925141309921027577007464493791 : Int) * 152416018899433004541673472 + (128631460702865395954453125 : Int) * 156074003353019396650673635328000) * (156074003353019396650673635328000 : Int) = (23793474449813137880352535506209 : Int) * 156074003353019396650673635328000 * 152416018899433004541673472 := rfl
  have hBridge57 : ((q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.lo)) = N3.frac (23793474449813137880352535506209) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1249312815907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-949710439645 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) - (1 : Rat)) = N3.frac (-949710439645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (568200247167583230061 : Int) * (-949710439645 : Int) * (156074003353019396650673635328000 : Int) = (-107925141308784627082672298033669 : Int) * 354871197835153445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) - (1 : Rat))) = N3.frac (-107925141308784627082672298033669) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (624829185449 : Int) * (1219328151195464036333387776 : Int) = (1029051685624570100444765625 : Int) * 70974239567030689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.hi) = N3.frac (1029051685624570100444765625) (1219328151195464036333387776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1219328151195464036333387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (156074003353019396650673635328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-107925141308784627082672298033669 : Int) * 1219328151195464036333387776 + (1029051685624570100444765625 : Int) * 156074003353019396650673635328000) * (156074003353019396650673635328000 : Int) = (23793474451160345774257701966331 : Int) * 156074003353019396650673635328000 * 1219328151195464036333387776 := rfl
  have hBridge77 : ((q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.hi)) = N3.frac (23793474451160345774257701966331) (156074003353019396650673635328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (156074003353019396650673635328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (167620495795 : Int) * 156074003353019396650673635328000 ≤ (23793474449813137880352535506209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17105573019065468746306299101184 rfl
  have hInt80 : (23793474449813137880352535506209 : Int) * 1099511627776 < ((167620495795 : Int)+1) * 156074003353019396650673635328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138968430333953927904367336226815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.lo))) = N3.frac (167620495795) 1099511627776 := root129_rdn_cert (167620495795 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (156074003353019396650673635328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((167620495805 : Int)-1) * 156074003353019396650673635328000 < (23793474451160345774257701966331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93710287222237182835223592697855 rfl
  have hInt84 : (23793474451160345774257701966331 : Int) * 1099511627776 ≤ (167620495805 : Int) * 156074003353019396650673635328000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62363716130782213815450042630144 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.hi))) = N3.frac (167620495805) 1099511627776 := root129_rup_cert (167620495805 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P02.g.lo = N3.frac (167620495795) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (167620495795 : Int) * 1099511627776 = (167620495795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.lo))) = q11EdgeS004G017082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P02.g.hi = N3.frac (167620495805) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (167620495805 : Int) * 1099511627776 = (167620495805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P02AtanValue.hi))) = q11EdgeS004G017082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P02.l.lo = N3.frac (1249312815897) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1249312815897 : Int) * 2199023255552 = (1249312815897 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.lo) = q11EdgeS004G017082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P02.l.hi = N3.frac (1249312815907) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1249312815907 : Int) * 2199023255552 = (1249312815907 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P02LogValue.hi) = q11EdgeS004G017082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P02.a.lo = N3.frac (78103648181) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (78103648181 : Int) * 68719476736 = (78103648181 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G017082P02AtanValue.lo = q11EdgeS004G017082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P02.a.hi = N3.frac (624829185449) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (624829185449 : Int) * 549755813888 = (624829185449 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G017082P02AtanValue.hi = q11EdgeS004G017082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P02_exact : edge (q11EdgeS004G017082X - pinnedEdge 2) q11EdgeS004G017082Y = q11EdgeS004G017082P02 := by
  rw [q11EdgeS004G017082P02U_exact]
  exact q11EdgeS004G017082P02AtU_exact

end Li2Lean.P0.Q11Data
end
