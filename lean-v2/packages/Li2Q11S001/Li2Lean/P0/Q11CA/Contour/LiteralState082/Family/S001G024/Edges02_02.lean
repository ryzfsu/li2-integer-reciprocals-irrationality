/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P02U : Rat := ((2381007651755868158429 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082P02LogArgument : Rat := ((5689283706227859945530419953484847843748041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082P02AtanArgument : Rat := ((2381007651755868158429 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082P02U_exact : q11EdgeS001G024082X - pinnedEdge 2 = q11EdgeS001G024082P02U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (16 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (2381007651755868158429 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 2) = N3.frac (2381007651755868158429) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P02U = N3.frac (2381007651755868158429) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2381007651755868158429 : Int) * 1253064208311491605000 = (2381007651755868158429 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 2) = q11EdgeS001G024082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P02LogArgument_exact : q11EdgeS001G024082P02U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P02LogArgument := by
  have hBridge1 : q11EdgeS001G024082P02U = N3.frac (2381007651755868158429) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381007651755868158429 : Int) * (2381007651755868158429 : Int) * (1570169910151305226732974699985476025000000 : Int) = (5669197437719993538304794953484847843748041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082P02U * q11EdgeS001G024082P02U) = N3.frac (5669197437719993538304794953484847843748041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02U ^ 2) = (q11EdgeS001G024082P02U * q11EdgeS001G024082P02U) := pow_two q11EdgeS001G024082P02U
  have hBridge8 : (q11EdgeS001G024082P02U ^ 2) = N3.frac (5669197437719993538304794953484847843748041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5669197437719993538304794953484847843748041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (5689283706227859945530419953484847843748041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P02U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (5689283706227859945530419953484847843748041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P02LogArgument = N3.frac (5689283706227859945530419953484847843748041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5689283706227859945530419953484847843748041 : Int) * 1570169910151305226732974699985476025000000 = (5689283706227859945530419953484847843748041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P02U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P02AtanArgument_exact : q11EdgeS001G024082P02U / q11EdgeS001G024082Y = q11EdgeS001G024082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P02U = N3.frac (2381007651755868158429) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2381007651755868158429 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (2381007651755868158429 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P02U / q11EdgeS001G024082Y) = N3.frac (2381007651755868158429) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P02AtanArgument = N3.frac (2381007651755868158429) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2381007651755868158429 : Int) * 141726033275000000000 = (2381007651755868158429 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P02U / q11EdgeS001G024082Y) = q11EdgeS001G024082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P02LogK : Int := 2
def q11EdgeS001G024082P02LogDown : Rat := ((248995090765 : Rat) / 274877906944)
def q11EdgeS001G024082P02LogUp : Rat := ((995980363061 : Rat) / 1099511627776)
def q11EdgeS001G024082P02LogY : Rat := ((-25882816179 : Rat) / 523872997709)
theorem q11EdgeS001G024082P02LogK_exact : logRed q11EdgeS001G024082P02LogArgument = q11EdgeS001G024082P02LogK := by
  have hBridge1 : q11EdgeS001G024082P02LogArgument = N3.frac (5689283706227859945530419953484847843748041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (762924245517310115962730961602840183789561 : Int) * 5689283706227859945530419953484847843748041 + (-2764345725291319526043913483300600759938282 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P02LogArgument.num = (5689283706227859945530419953484847843748041 : Int) ∧ q11EdgeS001G024082P02LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (762924245517310115962730961602840183789561) (-2764345725291319526043913483300600759938282) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5689283706227859945530419953484847843748041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5689283706227859945530419953484847843748041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5689283706227859945530419953484847843748041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5689283706227859945530419953484847843748041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (5689283706227859945530419953484847843748041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P02LogArgument / pow2z (2 : Int)) = N3.frac (5689283706227859945530419953484847843748041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6280679640605220906931898799941904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6280679640605220906931898799941904099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5689283706227859945530419953484847843748041 : Int) * 3 ≤ (4 : Int) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8054867443737303791136335339313072868755877 rfl
  have hBridge42 : (q11EdgeS001G024082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6280679640605220906931898799941904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6280679640605220906931898799941904099999999 rfl
  have hInt45 : (2 : Int) * 6280679640605220906931898799941904100000000 ≤ (5689283706227859945530419953484847843748041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4506491837473138022727462260570735331244123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5689283706227859945530419953484847843748041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G024082P02LogDown_exact : rdn (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK) = q11EdgeS001G024082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogArgument = N3.frac (5689283706227859945530419953484847843748041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5689283706227859945530419953484847843748041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (5689283706227859945530419953484847843748041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK) = N3.frac (5689283706227859945530419953484847843748041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6280679640605220906931898799941904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995980363060 : Int) * 6280679640605220906931898799941904100000000 ≤ (5689283706227859945530419953484847843748041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530240453567701319679304005389718721186816 rfl
  have hInt18 : (5689283706227859945530419953484847843748041 : Int) * 1099511627776 < ((995980363060 : Int)+1) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5750439187037519587252594794552185378813183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK)) = N3.frac (995980363060) 1099511627776 := root129_rdn_cert (995980363060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P02LogDown = N3.frac (248995090765) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995980363060 : Int) * 274877906944 = (248995090765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK)) = q11EdgeS001G024082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P02LogUp_exact : rup (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK) = q11EdgeS001G024082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogArgument = N3.frac (5689283706227859945530419953484847843748041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5689283706227859945530419953484847843748041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (5689283706227859945530419953484847843748041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK) = N3.frac (5689283706227859945530419953484847843748041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6280679640605220906931898799941904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995980363061 : Int)-1) * 6280679640605220906931898799941904100000000 < (5689283706227859945530419953484847843748041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530240453567701319679304005389718721186815 rfl
  have hInt18 : (5689283706227859945530419953484847843748041 : Int) * 1099511627776 ≤ (995980363061 : Int) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5750439187037519587252594794552185378813184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK)) = N3.frac (995980363061) 1099511627776 := root129_rup_cert (995980363061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P02LogUp = N3.frac (995980363061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995980363061 : Int) * 1099511627776 = (995980363061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P02LogArgument / pow2z q11EdgeS001G024082P02LogK)) = q11EdgeS001G024082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P02LogY_exact : logCoordinate q11EdgeS001G024082P02LogDown = q11EdgeS001G024082P02LogY := by
  have hBridge1 : q11EdgeS001G024082P02LogDown = N3.frac (248995090765) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((248995090765 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25882816179 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P02LogDown - (1 : Rat)) = N3.frac (-25882816179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((248995090765 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (523872997709 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P02LogDown + (1 : Rat)) = N3.frac (523872997709) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25882816179 : Int) * 274877906944 * (523872997709 : Int) = (-25882816179 : Int) * 274877906944 * (523872997709 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P02LogDown - (1 : Rat)) / (q11EdgeS001G024082P02LogDown + (1 : Rat))) = N3.frac (-25882816179) (523872997709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P02LogDown = ((q11EdgeS001G024082P02LogDown - (1 : Rat)) / (q11EdgeS001G024082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P02LogDown = N3.frac (-25882816179) (523872997709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt23 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25882816179 : Int) * 523872997709 = (-25882816179 : Int) * 523872997709 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P02LogDown = q11EdgeS001G024082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P02LogH0 : Rat := ((54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732 : Rat) / 54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035)
def q11EdgeS001G024082P02LogH1 : Rat := ((198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051 : Rat) / 595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705)
def q11EdgeS001G024082P02LogH2 : Rat := ((144947967971701675321466040358543367391183870661815226051942183221954592 : Rat) / 723475998624263718040240344874759628504303422613157652227552153605183435)
def q11EdgeS001G024082P02LogH3 : Rat := ((75462198901314518511707901586985934704758185941 : Rat) / 527232405639763237831894171855142059304641678327)
def q11EdgeS001G024082P02LogH4 : Rat := ((274991034234086931743260 : Rat) / 2469986259557525273238129)
def q11EdgeS001G024082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P02LogP1 : Rat := ((669920173355904160041 : Rat) / 274442917728613919248681)
def q11EdgeS001G024082P02LogP2 : Rat := ((448793038669204682058840585320489741121681 : Rat) / 75318915091394748261699167407877437043520239761)
def q11EdgeS001G024082P02LogP3 : Rat := ((300655510266196599837079805918979868873771445671482413478948921 : Rat) / 20670742817836106229721152710707417957265812074661647206501490103005241)
def q11EdgeS001G024082P02LogP4 : Rat := ((201415191557938249057857228576835503511312112377807546631794206611012105364048265761 : Rat) / 5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121)
def q11EdgeS001G024082P02LogP5 : Rat := ((134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201 : Rat) / 1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401)
def q11EdgeS001G024082P02LogP6 : Rat := ((90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241 : Rat) / 427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081)
theorem q11EdgeS001G024082P02LogH6_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 6 0 = q11EdgeS001G024082P02LogH6 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P02LogH5_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 5 1 = q11EdgeS001G024082P02LogH5 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669920173355904160041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 274442917728613919248681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH6)) = q11EdgeS001G024082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 5 0 q11EdgeS001G024082P02LogH6 q11EdgeS001G024082P02LogH5 q11EdgeS001G024082P02LogH6_exact hBridge32
theorem q11EdgeS001G024082P02LogH4_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 4 2 = q11EdgeS001G024082P02LogH4 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH4 = N3.frac (274991034234086931743260) (2469986259557525273238129) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669920173355904160041 : Int) * (1 : Int) * (274442917728613919248681 : Int) = (60901833941445832731 : Int) * 274442917728613919248681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH5) = N3.frac (60901833941445832731) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2469986259557525273238129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 274442917728613919248681 + (60901833941445832731 : Int) * 9) * (2469986259557525273238129 : Int) = (274991034234086931743260 : Int) * 9 * 274442917728613919248681 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH5)) = N3.frac (274991034234086931743260) (2469986259557525273238129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2469986259557525273238129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2469986259557525273238129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274991034234086931743260 : Int) * 2469986259557525273238129 = (274991034234086931743260 : Int) * 2469986259557525273238129 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH5)) = q11EdgeS001G024082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 4 1 q11EdgeS001G024082P02LogH5 q11EdgeS001G024082P02LogH4 q11EdgeS001G024082P02LogH5_exact hBridge32
theorem q11EdgeS001G024082P02LogH3_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 3 3 = q11EdgeS001G024082P02LogH3 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH3 = N3.frac (75462198901314518511707901586985934704758185941) (527232405639763237831894171855142059304641678327) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P02LogH4 = N3.frac (274991034234086931743260) (2469986259557525273238129) := rfl
  have hInt19 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2469986259557525273238129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75318915091394748261699167407877437043520239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669920173355904160041 : Int) * (274991034234086931743260 : Int) * (75318915091394748261699167407877437043520239761 : Int) = (20469115702824321429819168444071094462563740 : Int) * 274442917728613919248681 * 2469986259557525273238129 := rfl
  have hBridge23 : ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH4) = N3.frac (20469115702824321429819168444071094462563740) (75318915091394748261699167407877437043520239761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75318915091394748261699167407877437043520239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527232405639763237831894171855142059304641678327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75318915091394748261699167407877437043520239761 + (20469115702824321429819168444071094462563740 : Int) * 7) * (527232405639763237831894171855142059304641678327 : Int) = (75462198901314518511707901586985934704758185941 : Int) * 7 * 75318915091394748261699167407877437043520239761 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH4)) = N3.frac (75462198901314518511707901586985934704758185941) (527232405639763237831894171855142059304641678327) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527232405639763237831894171855142059304641678327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527232405639763237831894171855142059304641678327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75462198901314518511707901586985934704758185941 : Int) * 527232405639763237831894171855142059304641678327 = (75462198901314518511707901586985934704758185941 : Int) * 527232405639763237831894171855142059304641678327 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH4)) = q11EdgeS001G024082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 3 2 q11EdgeS001G024082P02LogH4 q11EdgeS001G024082P02LogH3 q11EdgeS001G024082P02LogH4_exact hBridge32
theorem q11EdgeS001G024082P02LogH2_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 2 4 = q11EdgeS001G024082P02LogH2 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH2 = N3.frac (144947967971701675321466040358543367391183870661815226051942183221954592) (723475998624263718040240344874759628504303422613157652227552153605183435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P02LogH3 = N3.frac (75462198901314518511707901586985934704758185941) (527232405639763237831894171855142059304641678327) := rfl
  have hInt19 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (527232405639763237831894171855142059304641678327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144695199724852743608048068974951925700860684522631530445510430721036687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669920173355904160041 : Int) * (75462198901314518511707901586985934704758185941 : Int) * (144695199724852743608048068974951925700860684522631530445510430721036687 : Int) = (50553649369786342683594276718288338064637227836739121286350500183581 : Int) * 274442917728613919248681 * 527232405639763237831894171855142059304641678327 := rfl
  have hBridge23 : ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH3) = N3.frac (50553649369786342683594276718288338064637227836739121286350500183581) (144695199724852743608048068974951925700860684522631530445510430721036687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144695199724852743608048068974951925700860684522631530445510430721036687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (723475998624263718040240344874759628504303422613157652227552153605183435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144695199724852743608048068974951925700860684522631530445510430721036687 + (50553649369786342683594276718288338064637227836739121286350500183581 : Int) * 5) * (723475998624263718040240344874759628504303422613157652227552153605183435 : Int) = (144947967971701675321466040358543367391183870661815226051942183221954592 : Int) * 5 * 144695199724852743608048068974951925700860684522631530445510430721036687 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH3)) = N3.frac (144947967971701675321466040358543367391183870661815226051942183221954592) (723475998624263718040240344874759628504303422613157652227552153605183435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723475998624263718040240344874759628504303422613157652227552153605183435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (723475998624263718040240344874759628504303422613157652227552153605183435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144947967971701675321466040358543367391183870661815226051942183221954592 : Int) * 723475998624263718040240344874759628504303422613157652227552153605183435 = (144947967971701675321466040358543367391183870661815226051942183221954592 : Int) * 723475998624263718040240344874759628504303422613157652227552153605183435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH3)) = q11EdgeS001G024082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 2 3 q11EdgeS001G024082P02LogH3 q11EdgeS001G024082P02LogH2 q11EdgeS001G024082P02LogH3_exact hBridge32
theorem q11EdgeS001G024082P02LogH1_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 1 5 = q11EdgeS001G024082P02LogH1 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH1 = N3.frac (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051) (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P02LogH2 = N3.frac (144947967971701675321466040358543367391183870661815226051942183221954592) (723475998624263718040240344874759628504303422613157652227552153605183435) := rfl
  have hInt19 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (723475998624263718040240344874759628504303422613157652227552153605183435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198552863969065604596207214533206075167632564666343472949565658198257120750242473399922386799235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669920173355904160041 : Int) * (144947967971701675321466040358543367391183870661815226051942183221954592 : Int) * (198552863969065604596207214533206075167632564666343472949565658198257120750242473399922386799235 : Int) = (97103567831188430226364615583339224461218040958203845687231745170410541027089888136002858272 : Int) * 274442917728613919248681 * 723475998624263718040240344874759628504303422613157652227552153605183435 := rfl
  have hBridge23 : ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH2) = N3.frac (97103567831188430226364615583339224461218040958203845687231745170410541027089888136002858272) (198552863969065604596207214533206075167632564666343472949565658198257120750242473399922386799235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198552863969065604596207214533206075167632564666343472949565658198257120750242473399922386799235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198552863969065604596207214533206075167632564666343472949565658198257120750242473399922386799235 + (97103567831188430226364615583339224461218040958203845687231745170410541027089888136002858272 : Int) * 3) * (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 : Int) = (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051 : Int) * 3 * 198552863969065604596207214533206075167632564666343472949565658198257120750242473399922386799235 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH2)) = N3.frac (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051) (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051 : Int) * 595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 = (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051 : Int) * 595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH2)) = q11EdgeS001G024082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 1 4 q11EdgeS001G024082P02LogH2 q11EdgeS001G024082P02LogH1 q11EdgeS001G024082P02LogH2_exact hBridge32
theorem q11EdgeS001G024082P02LogH0_exact : hsum (q11EdgeS001G024082P02LogY ^ 2) 0 6 = q11EdgeS001G024082P02LogH0 := by
  have hBridge1 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt2 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge6 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge8 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P02LogH0 = N3.frac (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732) (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P02LogH1 = N3.frac (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051) (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705) := rfl
  have hInt19 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669920173355904160041 : Int) * (198844174672559169886886308379956092841016218789218084486627353433768352373323743064330395374051 : Int) * (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) = (44403241322484175469747441237232009337763073163373640131681519061754106528227388371820021409605084808176684387498697 : Int) * 274442917728613919248681 * 595658591907196813788621643599618225502897693999030418848696974594771362250727420199767160397705 := rfl
  have hBridge23 : ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH1) = N3.frac (44403241322484175469747441237232009337763073163373640131681519061754106528227388371820021409605084808176684387498697) (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 + (44403241322484175469747441237232009337763073163373640131681519061754106528227388371820021409605084808176684387498697 : Int) * 1) * (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) = (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732 : Int) * 1 * 54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH1)) = N3.frac (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732) (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732 : Int) * 54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 = (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732 : Int) * 54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P02LogY ^ 2) * q11EdgeS001G024082P02LogH1)) = q11EdgeS001G024082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 0 5 q11EdgeS001G024082P02LogH1 q11EdgeS001G024082P02LogH0 q11EdgeS001G024082P02LogH1_exact hBridge32
theorem q11EdgeS001G024082P02LogP0_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P02LogP0 := by
  have hBridge1 : q11EdgeS001G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P02LogP1_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P02LogP1 := by
  have hBridge1 : q11EdgeS001G024082P02LogP1 = N3.frac (669920173355904160041) (274442917728613919248681) := rfl
  have hBridge2 : q11EdgeS001G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt4 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge8 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge10 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (669920173355904160041 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 1 * 274442917728613919248681 := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogP0 * (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669920173355904160041 : Int) * 274442917728613919248681 = (669920173355904160041 : Int) * 274442917728613919248681 := rfl
  have hBridge19 : (q11EdgeS001G024082P02LogP0 * (q11EdgeS001G024082P02LogY ^ 2)) = q11EdgeS001G024082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 0 q11EdgeS001G024082P02LogP0 q11EdgeS001G024082P02LogP1 q11EdgeS001G024082P02LogP0_exact hBridge19
theorem q11EdgeS001G024082P02LogP2_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P02LogP2 := by
  have hBridge1 : q11EdgeS001G024082P02LogP2 = N3.frac (448793038669204682058840585320489741121681) (75318915091394748261699167407877437043520239761) := rfl
  have hBridge2 : q11EdgeS001G024082P02LogP1 = N3.frac (669920173355904160041) (274442917728613919248681) := rfl
  have hBridge3 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt4 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge8 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge10 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge9.trans hBridge8
  have hInt11 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75318915091394748261699167407877437043520239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (669920173355904160041 : Int) * (669920173355904160041 : Int) * (75318915091394748261699167407877437043520239761 : Int) = (448793038669204682058840585320489741121681 : Int) * 274442917728613919248681 * 274442917728613919248681 := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogP1 * (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (448793038669204682058840585320489741121681) (75318915091394748261699167407877437043520239761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75318915091394748261699167407877437043520239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75318915091394748261699167407877437043520239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448793038669204682058840585320489741121681 : Int) * 75318915091394748261699167407877437043520239761 = (448793038669204682058840585320489741121681 : Int) * 75318915091394748261699167407877437043520239761 := rfl
  have hBridge19 : (q11EdgeS001G024082P02LogP1 * (q11EdgeS001G024082P02LogY ^ 2)) = q11EdgeS001G024082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 1 q11EdgeS001G024082P02LogP1 q11EdgeS001G024082P02LogP2 q11EdgeS001G024082P02LogP1_exact hBridge19
theorem q11EdgeS001G024082P02LogP3_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P02LogP3 := by
  have hBridge1 : q11EdgeS001G024082P02LogP3 = N3.frac (300655510266196599837079805918979868873771445671482413478948921) (20670742817836106229721152710707417957265812074661647206501490103005241) := rfl
  have hBridge2 : q11EdgeS001G024082P02LogP2 = N3.frac (448793038669204682058840585320489741121681) (75318915091394748261699167407877437043520239761) := rfl
  have hBridge3 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt4 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge8 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge10 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge9.trans hBridge8
  have hInt11 : (75318915091394748261699167407877437043520239761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20670742817836106229721152710707417957265812074661647206501490103005241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448793038669204682058840585320489741121681 : Int) * (669920173355904160041 : Int) * (20670742817836106229721152710707417957265812074661647206501490103005241 : Int) = (300655510266196599837079805918979868873771445671482413478948921 : Int) * 75318915091394748261699167407877437043520239761 * 274442917728613919248681 := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogP2 * (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (300655510266196599837079805918979868873771445671482413478948921) (20670742817836106229721152710707417957265812074661647206501490103005241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20670742817836106229721152710707417957265812074661647206501490103005241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20670742817836106229721152710707417957265812074661647206501490103005241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300655510266196599837079805918979868873771445671482413478948921 : Int) * 20670742817836106229721152710707417957265812074661647206501490103005241 = (300655510266196599837079805918979868873771445671482413478948921 : Int) * 20670742817836106229721152710707417957265812074661647206501490103005241 := rfl
  have hBridge19 : (q11EdgeS001G024082P02LogP2 * (q11EdgeS001G024082P02LogY ^ 2)) = q11EdgeS001G024082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 2 q11EdgeS001G024082P02LogP2 q11EdgeS001G024082P02LogP3 q11EdgeS001G024082P02LogP2_exact hBridge19
theorem q11EdgeS001G024082P02LogP4_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P02LogP4 := by
  have hBridge1 : q11EdgeS001G024082P02LogP4 = N3.frac (201415191557938249057857228576835503511312112377807546631794206611012105364048265761) (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121) := rfl
  have hBridge2 : q11EdgeS001G024082P02LogP3 = N3.frac (300655510266196599837079805918979868873771445671482413478948921) (20670742817836106229721152710707417957265812074661647206501490103005241) := rfl
  have hBridge3 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt4 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge8 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge10 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge9.trans hBridge8
  have hInt11 : (20670742817836106229721152710707417957265812074661647206501490103005241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300655510266196599837079805918979868873771445671482413478948921 : Int) * (669920173355904160041 : Int) * (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 : Int) = (201415191557938249057857228576835503511312112377807546631794206611012105364048265761 : Int) * 20670742817836106229721152710707417957265812074661647206501490103005241 * 274442917728613919248681 := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogP3 * (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (201415191557938249057857228576835503511312112377807546631794206611012105364048265761) (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201415191557938249057857228576835503511312112377807546631794206611012105364048265761 : Int) * 5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 = (201415191557938249057857228576835503511312112377807546631794206611012105364048265761 : Int) * 5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 := rfl
  have hBridge19 : (q11EdgeS001G024082P02LogP3 * (q11EdgeS001G024082P02LogY ^ 2)) = q11EdgeS001G024082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 3 q11EdgeS001G024082P02LogP3 q11EdgeS001G024082P02LogP4 q11EdgeS001G024082P02LogP3_exact hBridge19
theorem q11EdgeS001G024082P02LogP5_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P02LogP5 := by
  have hBridge1 : q11EdgeS001G024082P02LogP5 = N3.frac (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201) (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401) := rfl
  have hBridge2 : q11EdgeS001G024082P02LogP4 = N3.frac (201415191557938249057857228576835503511312112377807546631794206611012105364048265761) (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121) := rfl
  have hBridge3 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt4 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge8 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge10 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge9.trans hBridge8
  have hInt11 : (5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201415191557938249057857228576835503511312112377807546631794206611012105364048265761 : Int) * (669920173355904160041 : Int) * (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 : Int) = (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201 : Int) * 5672938970544731559891634700948745004789501847609813512844733091378774878578356382854925337121 * 274442917728613919248681 := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogP4 * (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201) (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201 : Int) * 1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 = (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201 : Int) * 1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 := rfl
  have hBridge19 : (q11EdgeS001G024082P02LogP4 * (q11EdgeS001G024082P02LogY ^ 2)) = q11EdgeS001G024082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 4 q11EdgeS001G024082P02LogP4 q11EdgeS001G024082P02LogP5 q11EdgeS001G024082P02LogP4_exact hBridge19
theorem q11EdgeS001G024082P02LogP6_exact : (q11EdgeS001G024082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P02LogP6 := by
  have hBridge1 : q11EdgeS001G024082P02LogP6 = N3.frac (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241) (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081) := rfl
  have hBridge2 : q11EdgeS001G024082P02LogP5 = N3.frac (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201) (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401) := rfl
  have hBridge3 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hInt4 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge8 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge10 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge9.trans hBridge8
  have hInt11 : (1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134932100045006635903081928294177120852779099488157116497890136326386629139239714759433685198051444656201 : Int) * (669920173355904160041 : Int) * (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 : Int) = (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241 : Int) * 1556897923172655505265794994016457810423679583172914266071910633102832379969580286373165005607031423933873674959587401 * 274442917728613919248681 := rfl
  have hBridge15 : (q11EdgeS001G024082P02LogP5 * (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241) (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241 : Int) * 427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 = (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241 : Int) * 427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 := rfl
  have hBridge19 : (q11EdgeS001G024082P02LogP5 * (q11EdgeS001G024082P02LogY ^ 2)) = q11EdgeS001G024082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02LogY ^ 2) 5 q11EdgeS001G024082P02LogP5 q11EdgeS001G024082P02LogP6 q11EdgeS001G024082P02LogP5_exact hBridge19
def q11EdgeS001G024082P02LogPositive : QI := ⟨((1415511838327 : Rat) / 1099511627776), ((1415511838329 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P02LogPositive_exact : logPos q11EdgeS001G024082P02LogArgument q11EdgeS001G024082P02LogK = q11EdgeS001G024082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P02LogArgument q11EdgeS001G024082P02LogK q11EdgeS001G024082P02LogDown q11EdgeS001G024082P02LogUp q11EdgeS001G024082P02LogY q11EdgeS001G024082P02LogH0 q11EdgeS001G024082P02LogP6 q11EdgeS001G024082P02LogPositive
    q11EdgeS001G024082P02LogDown_exact q11EdgeS001G024082P02LogUp_exact q11EdgeS001G024082P02LogY_exact q11EdgeS001G024082P02LogH0_exact q11EdgeS001G024082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02LogDown = N3.frac (248995090765) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G024082P02LogUp = N3.frac (995980363061) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P02LogY = N3.frac (-25882816179) (523872997709) := rfl
  have hBridge7 : q11EdgeS001G024082P02LogH0 = N3.frac (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732) (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035) := rfl
  have hBridge8 : q11EdgeS001G024082P02LogP6 = N3.frac (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241) (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (248995090765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248995090764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (523872997709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523872997708 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25882816179 : Int) * 1 < (0 : Int) * 523872997709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25882816178 rfl
  have hBridge16 : q11EdgeS001G024082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082P02LogY) = N3.frac (25882816179) (523872997709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25882816179) (523872997709))
  have hInt18 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25882816179 : Int) * (54535830552365426859772572231813255374166548484215372952648553677660887405463537411432595217655704922493755307973057732 : Int) * (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) = (-1411540877355966377046362696822022264705136639747837581179330986029111167413628979107199355067497105819571310911672186361910646028 : Int) * 523872997709 * 54491427311042942684302824790576023364828785411051999312516872158599133298935310023060775196246099837685578623585559035 := rfl
  have hBridge22 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0) = N3.frac (-1411540877355966377046362696822022264705136639747837581179330986029111167413628979107199355067497105819571310911672186361910646028) (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1411540877355966377046362696822022264705136639747837581179330986029111167413628979107199355067497105819571310911672186361910646028 : Int) * (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) = (-2823081754711932754092725393644044529410273279495675162358661972058222334827257958214398710134994211639142621823344372723821292056 : Int) * 1 * 28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) = N3.frac (-2823081754711932754092725393644044529410273279495675162358661972058222334827257958214398710134994211639142621823344372723821292056) (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (223840249438753429833390294857657760543379226934635535991068792032468251275264617950025954540293941488438777624620840579045023924036261186801085797626429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25882816179 : Int) * (90393735853427049039426921683366218867081382008278517959300645836984687575787925468524953284710839178235813583044814927064241 : Int) * (223840249438753429833390294857657760543379226934635535991068792032468251275264617950025954540293941488438777624620840579045023924036261186801085797626429 : Int) = (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * 523872997709 * 427279608641122969174214012243009398446023671337281682821563866388745114124758623578325206983824306059637092973391300145425499228259673468081 := rfl
  have hBridge32 : ((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) = N3.frac (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139) (223840249438753429833390294857657760543379226934635535991068792032468251275264617950025954540293941488438777624620840579045023924036261186801085797626429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (523872997709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25882816179 : Int) * (-25882816179 : Int) * (274442917728613919248681 : Int) = (669920173355904160041 : Int) * 523872997709 * 523872997709 := rfl
  have hBridge37 : (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) = N3.frac (669920173355904160041) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082P02LogY ^ 2) = (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogY) := pow_two q11EdgeS001G024082P02LogY
  have hBridge39 : (q11EdgeS001G024082P02LogY ^ 2) = N3.frac (669920173355904160041) (274442917728613919248681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 274442917728613919248681 - (669920173355904160041 : Int) * 1) * (274442917728613919248681 : Int) = (273772997555258015088640 : Int) * 1 * 274442917728613919248681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2)) = N3.frac (273772997555258015088640) (274442917728613919248681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (223840249438753429833390294857657760543379226934635535991068792032468251275264617950025954540293941488438777624620840579045023924036261186801085797626429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274442917728613919248681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (223293851302670634739149490779414591510185290399559904619367018987086483698340219782448613073108060904394467449426583876393537141519052074789275183349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (273772997555258015088640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * 274442917728613919248681 * (223293851302670634739149490779414591510185290399559904619367018987086483698340219782448613073108060904394467449426583876393537141519052074789275183349760 : Int) = (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * 223840249438753429833390294857657760543379226934635535991068792032468251275264617950025954540293941488438777624620840579045023924036261186801085797626429 * (273772997555258015088640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))) = N3.frac (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139) (223293851302670634739149490779414591510185290399559904619367018987086483698340219782448613073108060904394467449426583876393537141519052074789275183349760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (223293851302670634739149490779414591510185290399559904619367018987086483698340219782448613073108060904394467449426583876393537141519052074789275183349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * (111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 : Int) = (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * 1 * 223293851302670634739149490779414591510185290399559904619367018987086483698340219782448613073108060904394467449426583876393537141519052074789275183349760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2)))) = N3.frac (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139) (111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G024082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G024082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G024082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((995980363061 : Int) * 274877906944 - (248995090765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G024082P02LogUp - q11EdgeS001G024082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995980363060 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (248995090765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (995980363060 : Int) = (1 : Int) * 1099511627776 * (248995090765 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082P02LogUp - q11EdgeS001G024082P02LogDown) / q11EdgeS001G024082P02LogDown) = N3.frac (1) (995980363060) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2823081754711932754092725393644044529410273279495675162358661972058222334827257958214398710134994211639142621823344372723821292056 : Int) * 111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 - (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * 28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815) * (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 : Int) = (-77288355433104363707984350941799019252915773958891114785106102497943135840951905540648492428724017679320905773592382223653372138927452221152228306870357 : Int) * 28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 * 111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) = N3.frac (-77288355433104363707984350941799019252915773958891114785106102497943135840951905540648492428724017679320905773592382223653372138927452221152228306870357) (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77288355433104363707984350941799019252915773958891114785106102497943135840951905540648492428724017679320905773592382223653372138927452221152228306870357 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160) * (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 : Int) = (95953003772222555872906557521408225891620959933064325264860291303865846986985677519939640148635930785235600290539427653310860909977366244278897221196998816207426585019 : Int) * 781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogK : Rat) * L2.lo)) = N3.frac (95953003772222555872906557521408225891620959933064325264860291303865846986985677519939640148635930785235600290539427653310860909977366244278897221196998816207426585019) (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2823081754711932754092725393644044529410273279495675162358661972058222334827257958214398710134994211639142621823344372723821292056 : Int) * 111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 + (2339644448827333997473905537434397084874949044753550736575128819594656268161864005989583816142732901619108980484460295876279041927155139 : Int) * 28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815) * (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 : Int) = (-77288355433104330952962067359123054618238249877331926535819475948232823789148431215460738162627933825147479775331759556127645356483309953245641326698411 : Int) * 28546587374878139543254392041775661492993280770821296659126020943365649643362523279850122221550797085668042402135976941708039250815 * 111646925651335317369574745389707295755092645199779952309683509493543241849170109891224306536554030452197233724713291938196768570759526037394637591674880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) = N3.frac (-77288355433104330952962067359123054618238249877331926535819475948232823789148431215460738162627933825147479775331759556127645356483309953245641326698411) (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995980363060 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (156305695911869444317404643545590214057129703279691933233556913290960538588838153847714029151175642633076127214598608713475475999063336452352492628344832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-77288355433104330952962067359123054618238249877331926535819475948232823789148431215460738162627933825147479775331759556127645356483309953245641326698411 : Int) * 995980363060 + (1 : Int) * 781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160) * (156305695911869444317404643545590214057129703279691933233556913290960538588838153847714029151175642633076127214598608713475475999063336452352492628344832 : Int) = (-15457671086463929666832403102130400374876079886658484284369113570176151548364897080355461423298073253703846624012686180115749485364314948137083764416495 : Int) * 781528479559347221587023217727951070285648516398459666167784566454802692944190769238570145755878213165380636072993043567377379995316682261762463141724160 * 995980363060 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogUp - q11EdgeS001G024082P02LogDown) / q11EdgeS001G024082P02LogDown)) = N3.frac (-15457671086463929666832403102130400374876079886658484284369113570176151548364897080355461423298073253703846624012686180115749485364314948137083764416495) (156305695911869444317404643545590214057129703279691933233556913290960538588838153847714029151175642633076127214598608713475475999063336452352492628344832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (156305695911869444317404643545590214057129703279691933233556913290960538588838153847714029151175642633076127214598608713475475999063336452352492628344832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15457671086463929666832403102130400374876079886658484284369113570176151548364897080355461423298073253703846624012686180115749485364314948137083764416495 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 156305695911869444317404643545590214057129703279691933233556913290960538588838153847714029151175642633076127214598608713475475999063336452352492628344832) * (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 : Int) = (95953003772297392162825971315951083235457689074400250891980483991840709794399063795400912454899094633090101341969243684710147750821698325844903332797733084827300101701 : Int) * 156305695911869444317404643545590214057129703279691933233556913290960538588838153847714029151175642633076127214598608713475475999063336452352492628344832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogUp - q11EdgeS001G024082P02LogDown) / q11EdgeS001G024082P02LogDown)) + ((q11EdgeS001G024082P02LogK : Rat) * L2.hi)) = N3.frac (95953003772297392162825971315951083235457689074400250891980483991840709794399063795400912454899094633090101341969243684710147750821698325844903332797733084827300101701) (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415511838327 : Int) * 74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 ≤ (95953003772222555872906557521408225891620959933064325264860291303865846986985677519939640148635930785235600290539427653310860909977366244278897221196998816207426585019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20608772783857961784924686681235907126388318894221984537462671231578186465742838369675204921763056793201503275685973849898215867459174570499485942172655354257545887744 rfl
  have hInt115 : (95953003772222555872906557521408225891620959933064325264860291303865846986985677519939640148635930785235600290539427653310860909977366244278897221196998816207426585019 : Int) * 1099511627776 < ((1415511838327 : Int)+1) * 74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53923591065719676992524274360019192197423070685404066999839781471402111857334436833893267535729601170110706432813271180254808805556103507747819273827344645742454112255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogK : Rat) * L2.lo))) = N3.frac (1415511838327) 1099511627776 := root129_rdn_cert (1415511838327 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415511838329 : Int)-1) * 74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 < (95953003772297392162825971315951083235457689074400250891980483991840709794399063795400912454899094633090101341969243684710147750821698325844903332797733084827300101701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28359779880291644109001629556058587168455282817192606554174484877971432007347001873507614646568455095789810471236930202033400420581679445539833413234622664516856446975 rfl
  have hInt119 : (95953003772297392162825971315951083235457689074400250891980483991840709794399063795400912454899094633090101341969243684710147750821698325844903332797733084827300101701 : Int) * 1099511627776 ≤ (1415511838329 : Int) * 74532363849577638777448961041255099323811389579626051537302452702980298323077275203568472457492657963312209708499245030153024673015278078247305216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46172583969285994668447331485196512155356106762433444983127967825008866315730273330060857810924202867522399237262314828119624252433598632707471802765377335483143553024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogUp - q11EdgeS001G024082P02LogDown) / q11EdgeS001G024082P02LogDown)) + ((q11EdgeS001G024082P02LogK : Rat) * L2.hi))) = N3.frac (1415511838329) 1099511627776 := root129_rup_cert (1415511838329 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082P02LogPositive.lo = N3.frac (1415511838327) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G024082P02LogPositive.hi = N3.frac (1415511838329) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415511838327 : Int) * 1099511627776 = (1415511838327 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogK : Rat) * L2.lo))) = q11EdgeS001G024082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415511838329 : Int) * 1099511627776 = (1415511838329 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082P02LogY * q11EdgeS001G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P02LogY) * q11EdgeS001G024082P02LogP6) / ((1 : Rat) - (q11EdgeS001G024082P02LogY ^ 2))))) + ((q11EdgeS001G024082P02LogUp - q11EdgeS001G024082P02LogDown) / q11EdgeS001G024082P02LogDown)) + ((q11EdgeS001G024082P02LogK : Rat) * L2.hi))) = q11EdgeS001G024082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082P02LogValue : QI := ⟨((1415511838327 : Rat) / 1099511627776), ((1415511838329 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P02LogValue_exact : logI q11EdgeS001G024082P02LogArgument = q11EdgeS001G024082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P02LogArgument q11EdgeS001G024082P02LogK q11EdgeS001G024082P02LogPositive q11EdgeS001G024082P02LogValue q11EdgeS001G024082P02LogK_exact q11EdgeS001G024082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02LogArgument = N3.frac (5689283706227859945530419953484847843748041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (5689283706227859945530419953484847843748041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5689283706227859945530419953484847843748040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P02LogPositive.lo = N3.frac (1415511838327) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082P02LogPositive.hi = N3.frac (1415511838329) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G024082P02LogValue.lo = N3.frac (1415511838327) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082P02LogValue.hi = N3.frac (1415511838329) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1415511838327 : Int) * 1099511627776 = (1415511838327 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082P02LogPositive.lo = q11EdgeS001G024082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1415511838329 : Int) * 1099511627776 = (1415511838329 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G024082P02LogPositive.hi = q11EdgeS001G024082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P02AtanMagnitude : Rat := ((2381007651755868158429 : Rat) / 141726033275000000000)
def q11EdgeS001G024082P02AtanReduced : Rat := ((141726033275000000000 : Rat) / 2381007651755868158429)
def q11EdgeS001G024082P02AtanRatio : Rat := ((141726033275000000000 : Rat) / 2381007651755868158429)
def q11EdgeS001G024082P02AtanDown : Rat := ((32723418891 : Rat) / 549755813888)
def q11EdgeS001G024082P02AtanUp : Rat := ((65446837783 : Rat) / 1099511627776)
def q11EdgeS001G024082P02AtanIndex : Nat := 0
theorem q11EdgeS001G024082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P02AtanArgument = q11EdgeS001G024082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P02AtanArgument = N3.frac (2381007651755868158429) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (2381007651755868158429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381007651755868158429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P02AtanMagnitude = N3.frac (2381007651755868158429) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2381007651755868158429 : Int) * 141726033275000000000 = (2381007651755868158429 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082P02AtanArgument = q11EdgeS001G024082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P02AtanMagnitude = q11EdgeS001G024082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P02AtanMagnitude = N3.frac (2381007651755868158429) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (2381007651755868158429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2239281618480868158428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (2381007651755868158429 : Int) = (141726033275000000000 : Int) * 1 * (2381007651755868158429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P02AtanMagnitude) = N3.frac (141726033275000000000) (2381007651755868158429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P02AtanReduced = N3.frac (141726033275000000000) (2381007651755868158429) := rfl
  have hInt14 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 2381007651755868158429 = (141726033275000000000 : Int) * 2381007651755868158429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P02AtanMagnitude) = q11EdgeS001G024082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P02AtanIndex_exact : atIdx q11EdgeS001G024082P02AtanReduced = q11EdgeS001G024082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P02AtanReduced = N3.frac (141726033275000000000) (2381007651755868158429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2381007651755868158429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381007651755868158428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 2381007651755868158429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247199385555868158428 rfl
  have hBridge13 : q11EdgeS001G024082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P02AtanIndex]
theorem q11EdgeS001G024082P02AtanRatio_exact : (q11EdgeS001G024082P02AtanReduced - (q11EdgeS001G024082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P02AtanReduced * ((q11EdgeS001G024082P02AtanIndex : Rat) / 4)) = q11EdgeS001G024082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P02AtanReduced = N3.frac (141726033275000000000) (2381007651755868158429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 2381007651755868158429) * (2381007651755868158429 : Int) = (141726033275000000000 : Int) * 2381007651755868158429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P02AtanReduced - ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (2381007651755868158429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2381007651755868158429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P02AtanReduced * ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P02AtanReduced * ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (2381007651755868158429 : Int) = (141726033275000000000 : Int) * 2381007651755868158429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P02AtanReduced - ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P02AtanReduced * ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (2381007651755868158429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P02AtanRatio = N3.frac (141726033275000000000) (2381007651755868158429) := rfl
  have hInt35 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2381007651755868158429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 2381007651755868158429 = (141726033275000000000 : Int) * 2381007651755868158429 := rfl
  have hBridge38 : ((q11EdgeS001G024082P02AtanReduced - ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P02AtanReduced * ((q11EdgeS001G024082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P02AtanDown_exact : rdn q11EdgeS001G024082P02AtanRatio = q11EdgeS001G024082P02AtanDown := by
  have hBridge1 : q11EdgeS001G024082P02AtanRatio = N3.frac (141726033275000000000) (2381007651755868158429) := rfl
  have hInt2 : 0 < (2381007651755868158429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65446837782 : Int) * 2381007651755868158429 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2263739415118161035522 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((65446837782 : Int)+1) * 2381007651755868158429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117268236637707122906 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P02AtanRatio) = N3.frac (65446837782) 1099511627776 := root129_rdn_cert (65446837782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65446837782 : Int) * 549755813888 = (32723418891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P02AtanRatio) = q11EdgeS001G024082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P02AtanUp_exact : rup q11EdgeS001G024082P02AtanRatio = q11EdgeS001G024082P02AtanUp := by
  have hBridge1 : q11EdgeS001G024082P02AtanRatio = N3.frac (141726033275000000000) (2381007651755868158429) := rfl
  have hInt2 : 0 < (2381007651755868158429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65446837783 : Int)-1) * 2381007651755868158429 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2263739415118161035521 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (65446837783 : Int) * 2381007651755868158429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117268236637707122907 rfl
  have hBridge5 : (rup q11EdgeS001G024082P02AtanRatio) = N3.frac (65446837783) 1099511627776 := root129_rup_cert (65446837783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P02AtanUp = N3.frac (65446837783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65446837783 : Int) * 1099511627776 = (65446837783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P02AtanRatio) = q11EdgeS001G024082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P02AtanH0 : Rat := ((969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G024082P02AtanH1 : Rat := ((3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G024082P02AtanH2 : Rat := ((2120372940674871907610852654657727320280725307660902823349323832242112613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G024082P02AtanH3 : Rat := ((1002021515356953818266356597614165192930742303831 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G024082P02AtanH4 : Rat := ((3314908604644987529413055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G024082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P02AtanP1 : Rat := ((1070822143915855669881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G024082P02AtanP2 : Rat := ((1146660063900549512040137558019175250554161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G024082P02AtanP3 : Rat := ((1227868987968678488309852441006407935050007872126440139126924841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G024082P02AtanP4 : Rat := ((1314829302144412290232116205249597156592641014966083495701796028791490851737594413921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G024082P02AtanP5 : Rat := ((1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G024082P02AtanP6 : Rat := ((1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G024082P02AtanH6_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 6 0 = q11EdgeS001G024082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P02AtanH5_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 5 1 = q11EdgeS001G024082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1070822143915855669881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH6)) = q11EdgeS001G024082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P02AtanDown ^ 2) 5 0 q11EdgeS001G024082P02AtanH6 q11EdgeS001G024082P02AtanH5 q11EdgeS001G024082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_370b120eab41487a : q11EdgeS001G024082P02AtanH4 = N3.frac (3314908604644987529413055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanH4_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 4 2 = q11EdgeS001G024082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH4 = N3.frac (3314908604644987529413055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_370b120eab41487a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1070822143915855669881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1070822143915855669881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH5) = N3.frac (-1070822143915855669881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1070822143915855669881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314908604644987529413055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH5)) = N3.frac (3314908604644987529413055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314908604644987529413055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314908604644987529413055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH5)) = q11EdgeS001G024082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P02AtanDown ^ 2) 4 1 q11EdgeS001G024082P02AtanH5 q11EdgeS001G024082P02AtanH4 q11EdgeS001G024082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7eae1eaab5a9e9b4 : q11EdgeS001G024082P02AtanH3 = N3.frac (1002021515356953818266356597614165192930742303831) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanH3_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 3 3 = q11EdgeS001G024082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH3 = N3.frac (1002021515356953818266356597614165192930742303831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7eae1eaab5a9e9b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P02AtanH4 = N3.frac (3314908604644987529413055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_370b120eab41487a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1070822143915855669881 : Int) * (3314908604644987529413055 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-394408615434562571239532125468483297530188495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH4) = N3.frac (-394408615434562571239532125468483297530188495) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-394408615434562571239532125468483297530188495 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002021515356953818266356597614165192930742303831 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH4)) = N3.frac (1002021515356953818266356597614165192930742303831) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002021515356953818266356597614165192930742303831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002021515356953818266356597614165192930742303831 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH4)) = q11EdgeS001G024082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P02AtanDown ^ 2) 3 2 q11EdgeS001G024082P02AtanH4 q11EdgeS001G024082P02AtanH3 q11EdgeS001G024082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8030e43974d255c7 : q11EdgeS001G024082P02AtanH2 = N3.frac (2120372940674871907610852654657727320280725307660902823349323832242112613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanH2_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 2 4 = q11EdgeS001G024082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH2 = N3.frac (2120372940674871907610852654657727320280725307660902823349323832242112613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8030e43974d255c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P02AtanH3 = N3.frac (1002021515356953818266356597614165192930742303831) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7eae1eaab5a9e9b4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1070822143915855669881 : Int) * (1002021515356953818266356597614165192930742303831 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1072986827324347783810430184719303814843251153515247128146725737614111 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH3) = N3.frac (-1072986827324347783810430184719303814843251153515247128146725737614111) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1072986827324347783810430184719303814843251153515247128146725737614111 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120372940674871907610852654657727320280725307660902823349323832242112613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH3)) = N3.frac (2120372940674871907610852654657727320280725307660902823349323832242112613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120372940674871907610852654657727320280725307660902823349323832242112613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120372940674871907610852654657727320280725307660902823349323832242112613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH3)) = q11EdgeS001G024082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P02AtanDown ^ 2) 2 3 q11EdgeS001G024082P02AtanH3 q11EdgeS001G024082P02AtanH2 q11EdgeS001G024082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea4bf65cc4bf8ba5 : q11EdgeS001G024082P02AtanH1 = N3.frac (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanH1_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 1 5 = q11EdgeS001G024082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH1 = N3.frac (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ea4bf65cc4bf8ba5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P02AtanH2 = N3.frac (2120372940674871907610852654657727320280725307660902823349323832242112613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8030e43974d255c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1070822143915855669881 : Int) * (2120372940674871907610852654657727320280725307660902823349323832242112613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2270542298234633782337681932886632300909793645232520992233999360114310709546487772357754309053 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH2) = N3.frac (-2270542298234633782337681932886632300909793645232520992233999360114310709546487772357754309053) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2270542298234633782337681932886632300909793645232520992233999360114310709546487772357754309053 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH2)) = N3.frac (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH2)) = q11EdgeS001G024082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P02AtanDown ^ 2) 1 4 q11EdgeS001G024082P02AtanH2 q11EdgeS001G024082P02AtanH1 q11EdgeS001G024082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0cb400ee1695fc0c : q11EdgeS001G024082P02AtanH0 = N3.frac (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanH0_exact : hsum (-q11EdgeS001G024082P02AtanDown ^ 2) 0 6 = q11EdgeS001G024082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge8 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (-1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P02AtanH0 = N3.frac (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cb400ee1695fc0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P02AtanH1 = N3.frac (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ea4bf65cc4bf8ba5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1070822143915855669881 : Int) * (3205512626345727277254875066995393087948994217139737266826466044933542202346151988865897063129801 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1144177967630958951879163393683224405606986650932208012539596141882054350753252013459003704121158800737425813769741227 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH1) = N3.frac (-1144177967630958951879163393683224405606986650932208012539596141882054350753252013459003704121158800737425813769741227) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1144177967630958951879163393683224405606986650932208012539596141882054350753252013459003704121158800737425813769741227 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH1)) = N3.frac (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P02AtanDown ^ 2)) * q11EdgeS001G024082P02AtanH1)) = q11EdgeS001G024082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P02AtanDown ^ 2) 0 5 q11EdgeS001G024082P02AtanH1 q11EdgeS001G024082P02AtanH0 q11EdgeS001G024082P02AtanH1_exact hBridge33
theorem q11EdgeS001G024082P02AtanP0_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_30666d706c558322 : q11EdgeS001G024082P02AtanP1 = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanP1_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP1 = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30666d706c558322
  have hBridge2 : q11EdgeS001G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge10 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1070822143915855669881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02AtanP0 * (q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1070822143915855669881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1070822143915855669881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P02AtanP0 * (q11EdgeS001G024082P02AtanDown ^ 2)) = q11EdgeS001G024082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02AtanDown ^ 2) 0 q11EdgeS001G024082P02AtanP0 q11EdgeS001G024082P02AtanP1 q11EdgeS001G024082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_847b988893cc8eb3 : q11EdgeS001G024082P02AtanP2 = N3.frac (1146660063900549512040137558019175250554161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanP2_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP2 = N3.frac (1146660063900549512040137558019175250554161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_847b988893cc8eb3
  have hBridge2 : q11EdgeS001G024082P02AtanP1 = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_30666d706c558322
  have hBridge3 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge10 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1070822143915855669881 : Int) * (1070822143915855669881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1146660063900549512040137558019175250554161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02AtanP1 * (q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (1146660063900549512040137558019175250554161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1146660063900549512040137558019175250554161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1146660063900549512040137558019175250554161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P02AtanP1 * (q11EdgeS001G024082P02AtanDown ^ 2)) = q11EdgeS001G024082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02AtanDown ^ 2) 1 q11EdgeS001G024082P02AtanP1 q11EdgeS001G024082P02AtanP2 q11EdgeS001G024082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d3ebbd63dfd1331 : q11EdgeS001G024082P02AtanP3 = N3.frac (1227868987968678488309852441006407935050007872126440139126924841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanP3_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP3 = N3.frac (1227868987968678488309852441006407935050007872126440139126924841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4d3ebbd63dfd1331
  have hBridge2 : q11EdgeS001G024082P02AtanP2 = N3.frac (1146660063900549512040137558019175250554161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_847b988893cc8eb3
  have hBridge3 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge10 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1146660063900549512040137558019175250554161 : Int) * (1070822143915855669881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1227868987968678488309852441006407935050007872126440139126924841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02AtanP2 * (q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (1227868987968678488309852441006407935050007872126440139126924841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1227868987968678488309852441006407935050007872126440139126924841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1227868987968678488309852441006407935050007872126440139126924841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P02AtanP2 * (q11EdgeS001G024082P02AtanDown ^ 2)) = q11EdgeS001G024082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02AtanDown ^ 2) 2 q11EdgeS001G024082P02AtanP2 q11EdgeS001G024082P02AtanP3 q11EdgeS001G024082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d953b24044d0db9a : q11EdgeS001G024082P02AtanP4 = N3.frac (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanP4_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP4 = N3.frac (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d953b24044d0db9a
  have hBridge2 : q11EdgeS001G024082P02AtanP3 = N3.frac (1227868987968678488309852441006407935050007872126440139126924841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4d3ebbd63dfd1331
  have hBridge3 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge10 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1227868987968678488309852441006407935050007872126440139126924841 : Int) * (1070822143915855669881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02AtanP3 * (q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P02AtanP3 * (q11EdgeS001G024082P02AtanDown ^ 2)) = q11EdgeS001G024082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02AtanDown ^ 2) 3 q11EdgeS001G024082P02AtanP3 q11EdgeS001G024082P02AtanP4 q11EdgeS001G024082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da029e8fb0bd82c8 : q11EdgeS001G024082P02AtanP5 = N3.frac (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanP5_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP5 = N3.frac (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da029e8fb0bd82c8
  have hBridge2 : q11EdgeS001G024082P02AtanP4 = N3.frac (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d953b24044d0db9a
  have hBridge3 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge10 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1314829302144412290232116205249597156592641014966083495701796028791490851737594413921 : Int) * (1070822143915855669881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02AtanP4 * (q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P02AtanP4 * (q11EdgeS001G024082P02AtanDown ^ 2)) = q11EdgeS001G024082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02AtanDown ^ 2) 4 q11EdgeS001G024082P02AtanP4 q11EdgeS001G024082P02AtanP5 q11EdgeS001G024082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68da0d383ec08970 : q11EdgeS001G024082P02AtanP6 = N3.frac (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanP6_exact : (q11EdgeS001G024082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P02AtanP6 = N3.frac (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68da0d383ec08970
  have hBridge2 : q11EdgeS001G024082P02AtanP5 = N3.frac (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da029e8fb0bd82c8
  have hBridge3 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32723418891 : Int) * (32723418891 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1070822143915855669881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P02AtanDown ^ 2) = (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanDown) := pow_two q11EdgeS001G024082P02AtanDown
  have hBridge10 : (q11EdgeS001G024082P02AtanDown ^ 2) = N3.frac (1070822143915855669881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1407948332205667935396531110201985657248343922332222693381046658950340520186202540870532037496101046813401 : Int) * (1070822143915855669881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P02AtanP5 * (q11EdgeS001G024082P02AtanDown ^ 2)) = N3.frac (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P02AtanP5 * (q11EdgeS001G024082P02AtanDown ^ 2)) = q11EdgeS001G024082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P02AtanDown ^ 2) 5 q11EdgeS001G024082P02AtanP5 q11EdgeS001G024082P02AtanP6 q11EdgeS001G024082P02AtanP5_exact hBridge19
def q11EdgeS001G024082P02AtanSeries : QI := ⟨((124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Rat) / (5005 * 2 ^ 507)), ((124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G024082P02AtanShifted : QI := ⟨((124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Rat) / (5005 * 2 ^ 507)), ((124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G024082P02AtanPositive : QI := ⟨((60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G024082P02AtanValue : QI := ⟨((830869559187 : Rat) / 549755813888), ((207717389797 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_fc1520f9659f713f : q11EdgeS001G024082P02AtanSeries.lo = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21ab31d4da496847 : q11EdgeS001G024082P02AtanSeries.hi = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanSeries_exact : atser q11EdgeS001G024082P02AtanRatio = q11EdgeS001G024082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P02AtanRatio q11EdgeS001G024082P02AtanDown q11EdgeS001G024082P02AtanUp q11EdgeS001G024082P02AtanH0 q11EdgeS001G024082P02AtanP6 q11EdgeS001G024082P02AtanSeries
    q11EdgeS001G024082P02AtanDown_exact q11EdgeS001G024082P02AtanUp_exact q11EdgeS001G024082P02AtanH0_exact q11EdgeS001G024082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02AtanDown = N3.frac (32723418891) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P02AtanUp = N3.frac (65446837783) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P02AtanH0 = N3.frac (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cb400ee1695fc0c
  have hBridge7 : q11EdgeS001G024082P02AtanP6 = N3.frac (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68da0d383ec08970
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32723418891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32723418891 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (32723418891 : Int) * (969721254711529008838676384673855419751557788973336397885706353338732530098938017451788516816243162588737887867390205013 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (31732594825431471123326048777672023316500860678368267777871015741723400997435814419319944032921522682305889863687196337590767100583 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanH0) = N3.frac (31732594825431471123326048777672023316500860678368267777871015741723400997435814419319944032921522682305889863687196337590767100583) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32723418891 : Int) * (1507662251615226718277757731430291675647631329448352348644977149598362319027405225275220732864256677187132814093295713262875281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) = N3.frac (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) / (13 : Rat)) = N3.frac (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31732594825431471123326048777672023316500860678368267777871015741723400997435814419319944032921522682305889863687196337590767100583 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanH0) - ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) / (13 : Rat))) = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31732594825431471123326048777672023316500860678368267777871015741723400997435814419319944032921522682305889863687196337590767100583 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (49335863405753305256138312333807311068527743705473657854473263509430382573123960895483268804005081488938310670826543979835692219252333371 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124677647925459484925499592727541664788328944703209531677257526516840022982743059420668551393904549477908106399828409153863197750046073512636410120654074811 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanH0) + ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) / (13 : Rat))) = N3.frac (124677647925459484925499592727541664788328944703209531677257526516840022982743059420668551393904549477908106399828409153863197750046073512636410120654074811) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65446837783 : Int) * 549755813888 - (32723418891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G024082P02AtanUp - q11EdgeS001G024082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((124677647925459484925499592727541664788328944703209531677257526516840022982743059420668551393904549477908106399828409153863197750046073512636410120654074811 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanH0) + ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P02AtanUp - q11EdgeS001G024082P02AtanDown)) = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P02AtanSeries.lo = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc1520f9659f713f
  have hBridge52 : q11EdgeS001G024082P02AtanSeries.hi = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21ab31d4da496847
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanH0) - ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) / (13 : Rat))) = q11EdgeS001G024082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanH0) + ((q11EdgeS001G024082P02AtanDown * q11EdgeS001G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P02AtanUp - q11EdgeS001G024082P02AtanDown)) = q11EdgeS001G024082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1399a379f69ecc94 : q11EdgeS001G024082P02AtanShifted.lo = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79b35e26d10481de : q11EdgeS001G024082P02AtanShifted.hi = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanShifted_exact : atanS q11EdgeS001G024082P02AtanReduced = q11EdgeS001G024082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P02AtanReduced q11EdgeS001G024082P02AtanRatio q11EdgeS001G024082P02AtanIndex q11EdgeS001G024082P02AtanSeries q11EdgeS001G024082P02AtanShifted
    q11EdgeS001G024082P02AtanIndex_exact q11EdgeS001G024082P02AtanRatio_exact q11EdgeS001G024082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02AtanSeries.lo = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc1520f9659f713f
  have hBridge5 : q11EdgeS001G024082P02AtanSeries.hi = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21ab31d4da496847
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P02AtanSeries.lo) = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P02AtanSeries.hi) = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P02AtanShifted.lo = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1399a379f69ecc94
  have hBridge17 : q11EdgeS001G024082P02AtanShifted.hi = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79b35e26d10481de
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P02AtanSeries.lo) = q11EdgeS001G024082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P02AtanSeries.hi) = q11EdgeS001G024082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a83e9f033c7e0b7b : q11EdgeS001G024082P02AtanPositive.lo = N3.frac (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05764f69310dc177 : q11EdgeS001G024082P02AtanPositive.hi = N3.frac (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P02AtanPositive_exact : atanP q11EdgeS001G024082P02AtanMagnitude = q11EdgeS001G024082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P02AtanMagnitude q11EdgeS001G024082P02AtanReduced q11EdgeS001G024082P02AtanShifted q11EdgeS001G024082P02AtanPositive
    q11EdgeS001G024082P02AtanReduced_exact q11EdgeS001G024082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02AtanMagnitude = N3.frac (2381007651755868158429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (2381007651755868158429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2239281618480868158428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P02AtanShifted.lo = N3.frac (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1399a379f69ecc94
  have hBridge24 : q11EdgeS001G024082P02AtanShifted.hi = N3.frac (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79b35e26d10481de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (124677647927366754395022485930430445810681825240352077295426249735840276960150894571155969231880883956159177849493318063807367689937640543675819040082539451 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P02AtanShifted.hi) = N3.frac (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (124677647925459446936884770297496617561828447671580008910894873302123475038330157159273970088454659955791127315915662671363981213607209039153401296357379141 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P02AtanShifted.lo) = N3.frac (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P02AtanPositive.lo = N3.frac (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a83e9f033c7e0b7b
  have hBridge46 : q11EdgeS001G024082P02AtanPositive.hi = N3.frac (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05764f69310dc177
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P02AtanShifted.hi) = q11EdgeS001G024082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P02AtanShifted.lo) = q11EdgeS001G024082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P02AtanValue_exact : atanI q11EdgeS001G024082P02AtanArgument = q11EdgeS001G024082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P02AtanArgument q11EdgeS001G024082P02AtanMagnitude q11EdgeS001G024082P02AtanPositive q11EdgeS001G024082P02AtanValue
    q11EdgeS001G024082P02AtanMagnitude_exact q11EdgeS001G024082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02AtanArgument = N3.frac (2381007651755868158429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (2381007651755868158429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381007651755868158429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P02AtanPositive.lo = N3.frac (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a83e9f033c7e0b7b
  have hBridge10 : q11EdgeS001G024082P02AtanPositive.hi = N3.frac (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05764f69310dc177
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661739118374 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8300901390834020010480414818389573946593010797165324085997993208184375453772357847843825228961753650735765650921330464375862606869396520865896606316211749133473697234944 rfl
  have hInt13 : (60451207862606335281393681569192326890253570502958715859386709277933729944684897664808934296436156917778680031314027782590287709933425727903600177281452334604603867545969 : Int) * 1099511627776 < ((1661739118374 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31697438434654725251765714167504307295702627485172418275730213084103587561377535089633632808370156277340864852151028313458933215914188421106538160736588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P02AtanPositive.lo) = N3.frac (1661739118374) 1099511627776 := root129_rdn_cert (1661739118374 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661739118376 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8301698289722739547922414020189523851527367617969584765680731629121897011285366837306011001418253258261319068616055489126152534452877259387459318238983023354471207927807 rfl
  have hInt17 : (60451207862642714284319993833217953070652122955153887863874924232989003898227485256403011119099839426906681078320939853601432475843151526014164265337882014494824928099983 : Int) * 1099511627776 ≤ (1661739118376 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31696641535766005714323714965704357390768270664368157596047474663166066003864526100171447035913656669815311434456303288708643288330707682584975448813816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G024082P02AtanPositive.hi) = N3.frac (1661739118376) 1099511627776 := root129_rup_cert (1661739118376 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P02AtanValue.lo = N3.frac (830869559187) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G024082P02AtanValue.hi = N3.frac (207717389797) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661739118374 : Int) * 549755813888 = (830869559187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P02AtanPositive.lo) = q11EdgeS001G024082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661739118376 : Int) * 137438953472 = (207717389797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P02AtanPositive.hi) = q11EdgeS001G024082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P02 : EV := ⟨⟨((-556445265627 : Rat) / 1099511627776), ((-556445265623 : Rat) / 1099511627776)⟩, ⟨((1415511838327 : Rat) / 2199023255552), ((1415511838329 : Rat) / 2199023255552)⟩, ⟨((830869559187 : Rat) / 549755813888), ((207717389797 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G024082P02AtU_exact : edge q11EdgeS001G024082P02U q11EdgeS001G024082Y = q11EdgeS001G024082P02 := by
  refine q11Edge082_exact q11EdgeS001G024082P02U q11EdgeS001G024082Y q11EdgeS001G024082P02LogArgument q11EdgeS001G024082P02AtanArgument q11EdgeS001G024082P02LogValue q11EdgeS001G024082P02AtanValue q11EdgeS001G024082P02
    q11EdgeS001G024082P02LogArgument_exact q11EdgeS001G024082P02AtanArgument_exact q11EdgeS001G024082P02LogValue_exact q11EdgeS001G024082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P02U = N3.frac (2381007651755868158429) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (2381007651755868158429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2381007651755868158429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P02LogValue.lo = N3.frac (1415511838327) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082P02LogValue.hi = N3.frac (1415511838329) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1415511838327 : Int) * (2199023255552 : Int) = (1415511838327 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) = N3.frac (1415511838327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1415511838329 : Int) * (2199023255552 : Int) = (1415511838329 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) = N3.frac (1415511838329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P02AtanValue.lo = N3.frac (830869559187) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G024082P02AtanValue.hi = N3.frac (207717389797) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1415511838327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783511417225 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) - (1 : Rat)) = N3.frac (-783511417225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110220693391073030644808705638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2381007651755868158429 : Int) * (-783511417225 : Int) * (110220693391073030644808705638400 : Int) = (-74621867186032380820838264781581 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) - (1 : Rat))) = N3.frac (-74621867186032380820838264781581) (110220693391073030644808705638400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (830869559187 : Int) * (2152747917794395129781420032 : Int) = (367987021226629199835703125 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.lo) = N3.frac (367987021226629199835703125) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110220693391073030644808705638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110220693391073030644808705638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-74621867186032380820838264781581 : Int) * 2152747917794395129781420032 + (367987021226629199835703125 : Int) * 110220693391073030644808705638400) * (110220693391073030644808705638400 : Int) = (-55780931699228965789250264781581 : Int) * 110220693391073030644808705638400 * 2152747917794395129781420032 := rfl
  have hBridge57 : ((q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.lo)) = N3.frac (-55780931699228965789250264781581) (110220693391073030644808705638400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1415511838329 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783511417223 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) - (1 : Rat)) = N3.frac (-783511417223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2381007651755868158429 : Int) * (-783511417223 : Int) * (2755517334776825766120217640960000 : Int) = (-1865546679646047505217444883222667 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1865546679646047505217444883222667) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538186979448598782445355008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (207717389797 : Int) * (538186979448598782445355008 : Int) = (91996755306768023422421875 : Int) * 250612841662298321 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.hi) = N3.frac (91996755306768023422421875) (538186979448598782445355008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538186979448598782445355008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1865546679646047505217444883222667 : Int) * 538186979448598782445355008 + (91996755306768023422421875 : Int) * 2755517334776825766120217640960000) * (2755517334776825766120217640960000 : Int) = (-1394523292475395225294644883222667 : Int) * 2755517334776825766120217640960000 * 538186979448598782445355008 := rfl
  have hBridge77 : ((q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.hi)) = N3.frac (-1394523292475395225294644883222667) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110220693391073030644808705638400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-556445265627 : Int) * 110220693391073030644808705638400 ≤ (-55780931699228965789250264781581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106638108638916104926410198482944 rfl
  have hInt80 : (-55780931699228965789250264781581 : Int) * 1099511627776 < ((-556445265627 : Int)+1) * 110220693391073030644808705638400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3582584752156925718398507155455 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.lo))) = N3.frac (-556445265627) 1099511627776 := root129_rdn_cert (-556445265627 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755517334776825766120217640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-556445265623 : Int)-1) * 2755517334776825766120217640960000 < (-1394523292475395225294644883222667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258609595678560372653836529041407 rfl
  have hInt84 : (-1394523292475395225294644883222667 : Int) * 1099511627776 ≤ (-556445265623 : Int) * 2755517334776825766120217640960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2496907739098265393466381111918592 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.hi))) = N3.frac (-556445265623) 1099511627776 := root129_rup_cert (-556445265623 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P02.g.lo = N3.frac (-556445265627) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-556445265627 : Int) * 1099511627776 = (-556445265627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.lo))) = q11EdgeS001G024082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P02.g.hi = N3.frac (-556445265623) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-556445265623 : Int) * 1099511627776 = (-556445265623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P02AtanValue.hi))) = q11EdgeS001G024082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P02.l.lo = N3.frac (1415511838327) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415511838327 : Int) * 2199023255552 = (1415511838327 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.lo) = q11EdgeS001G024082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P02.l.hi = N3.frac (1415511838329) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1415511838329 : Int) * 2199023255552 = (1415511838329 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P02LogValue.hi) = q11EdgeS001G024082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P02.a.lo = N3.frac (830869559187) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830869559187 : Int) * 549755813888 = (830869559187 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G024082P02AtanValue.lo = q11EdgeS001G024082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P02.a.hi = N3.frac (207717389797) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207717389797 : Int) * 137438953472 = (207717389797 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G024082P02AtanValue.hi = q11EdgeS001G024082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P02_exact : edge (q11EdgeS001G024082X - pinnedEdge 2) q11EdgeS001G024082Y = q11EdgeS001G024082P02 := by
  rw [q11EdgeS001G024082P02U_exact]
  exact q11EdgeS001G024082P02AtU_exact

end Li2Lean.P0.Q11Data
end
