/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082P01U : Rat := ((5066840553297632835767 : Rat) / 2522200012761552102500)
def q11EdgeS003G002082P01LogArgument : Rat := ((25963920909848600505226459223228705994478289 : Rat) / 6361492904374373588708212064822170506250000)
def q11EdgeS003G002082P01AtanArgument : Rat := ((5066840553297632835767 : Rat) / 539488384775000000000)
theorem q11EdgeS003G002082P01U_exact : q11EdgeS003G002082X - pinnedEdge 1 = q11EdgeS003G002082P01U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (12 : Int) * 5044400025523104205000) * (2522200012761552102500 : Int) = (5066840553297632835767 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 1) = N3.frac (5066840553297632835767) (2522200012761552102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P01U = N3.frac (5066840553297632835767) (2522200012761552102500) := rfl
  have hInt9 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5066840553297632835767 : Int) * 2522200012761552102500 = (5066840553297632835767 : Int) * 2522200012761552102500 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 1) = q11EdgeS003G002082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P01LogArgument_exact : q11EdgeS003G002082P01U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P01LogArgument := by
  have hBridge1 : q11EdgeS003G002082P01U = N3.frac (5066840553297632835767) (2522200012761552102500) := rfl
  have hInt2 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5066840553297632835767 : Int) * (5066840553297632835767 : Int) * (6361492904374373588708212064822170506250000 : Int) = (25672873192541462053425834223228705994478289 : Int) * 2522200012761552102500 * 2522200012761552102500 := rfl
  have hBridge6 : (q11EdgeS003G002082P01U * q11EdgeS003G002082P01U) = N3.frac (25672873192541462053425834223228705994478289) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01U ^ 2) = (q11EdgeS003G002082P01U * q11EdgeS003G002082P01U) := pow_two q11EdgeS003G002082P01U
  have hBridge8 : (q11EdgeS003G002082P01U ^ 2) = N3.frac (25672873192541462053425834223228705994478289) (6361492904374373588708212064822170506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25672873192541462053425834223228705994478289 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 6361492904374373588708212064822170506250000) * (6361492904374373588708212064822170506250000 : Int) = (25963920909848600505226459223228705994478289 : Int) * 6361492904374373588708212064822170506250000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P01U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (25963920909848600505226459223228705994478289) (6361492904374373588708212064822170506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P01LogArgument = N3.frac (25963920909848600505226459223228705994478289) (6361492904374373588708212064822170506250000) := rfl
  have hInt23 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25963920909848600505226459223228705994478289 : Int) * 6361492904374373588708212064822170506250000 = (25963920909848600505226459223228705994478289 : Int) * 6361492904374373588708212064822170506250000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P01U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P01AtanArgument_exact : q11EdgeS003G002082P01U / q11EdgeS003G002082Y = q11EdgeS003G002082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P01U = N3.frac (5066840553297632835767) (2522200012761552102500) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5066840553297632835767 : Int) * 1008880005104620841 * (539488384775000000000 : Int) = (5066840553297632835767 : Int) * 2522200012761552102500 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P01U / q11EdgeS003G002082Y) = N3.frac (5066840553297632835767) (539488384775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P01AtanArgument = N3.frac (5066840553297632835767) (539488384775000000000) := rfl
  have hInt10 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5066840553297632835767 : Int) * 539488384775000000000 = (5066840553297632835767 : Int) * 539488384775000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P01U / q11EdgeS003G002082Y) = q11EdgeS003G002082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P01LogK : Int := 2
def q11EdgeS003G002082P01LogDown : Rat := ((1121892037457 : Rat) / 1099511627776)
def q11EdgeS003G002082P01LogUp : Rat := ((560946018729 : Rat) / 549755813888)
def q11EdgeS003G002082P01LogY : Rat := ((22380409681 : Rat) / 2221403665233)
theorem q11EdgeS003G002082P01LogK_exact : logRed q11EdgeS003G002082P01LogArgument = q11EdgeS003G002082P01LogK := by
  have hBridge1 : q11EdgeS003G002082P01LogArgument = N3.frac (25963920909848600505226459223228705994478289) (6361492904374373588708212064822170506250000) := rfl
  have hInt2 : (6361492904374373588708212064822170506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2055350569574269592480828170950793652551391 : Int) * 25963920909848600505226459223228705994478289 + (8388747803796667319570841552847862116132529 : Int) * 6361492904374373588708212064822170506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P01LogArgument.num = (25963920909848600505226459223228705994478289 : Int) ∧ q11EdgeS003G002082P01LogArgument.den = (6361492904374373588708212064822170506250000 : Nat) := N3.canonical hInt2 (-2055350569574269592480828170950793652551391) (8388747803796667319570841552847862116132529) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25963920909848600505226459223228705994478289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25963920909848600505226459223228705994478289 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25963920909848600505226459223228705994478289 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6361492904374373588708212064822170506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6361492904374373588708212064822170506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6361492904374373588708212064822170506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25963920909848600505226459223228705994478289 : Int) * 1 * (25445971617497494354832848259288682025000000 : Int) = (25963920909848600505226459223228705994478289 : Int) * 6361492904374373588708212064822170506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P01LogArgument / pow2z (2 : Int)) = N3.frac (25963920909848600505226459223228705994478289) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25963920909848600505226459223228705994478289 : Int) * 3 ≤ (4 : Int) * 25445971617497494354832848259288682025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23892123740444175903652015367468610116565133 rfl
  have hBridge42 : (q11EdgeS003G002082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt45 : (2 : Int) * 25445971617497494354832848259288682025000000 ≤ (25963920909848600505226459223228705994478289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26999819494550812806013681151108753933434867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25963920909848600505226459223228705994478289 : Int) - (Nat.log2 6361492904374373588708212064822170506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G002082P01LogDown_exact : rdn (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK) = q11EdgeS003G002082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogArgument = N3.frac (25963920909848600505226459223228705994478289) (6361492904374373588708212064822170506250000) := rfl
  have hInt10 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25963920909848600505226459223228705994478289 : Int) * 1 * (25445971617497494354832848259288682025000000 : Int) = (25963920909848600505226459223228705994478289 : Int) * 6361492904374373588708212064822170506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK) = N3.frac (25963920909848600505226459223228705994478289) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25445971617497494354832848259288682025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1121892037457 : Int) * 25445971617497494354832848259288682025000000 ≤ (25963920909848600505226459223228705994478289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7699877881300327753187775751489795856355264 rfl
  have hInt18 : (25963920909848600505226459223228705994478289 : Int) * 1099511627776 < ((1121892037457 : Int)+1) * 25445971617497494354832848259288682025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17746093736197166601645072507798886168644735 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK)) = N3.frac (1121892037457) 1099511627776 := root129_rdn_cert (1121892037457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P01LogDown = N3.frac (1121892037457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121892037457 : Int) * 1099511627776 = (1121892037457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK)) = q11EdgeS003G002082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P01LogUp_exact : rup (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK) = q11EdgeS003G002082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogArgument = N3.frac (25963920909848600505226459223228705994478289) (6361492904374373588708212064822170506250000) := rfl
  have hInt10 : (6361492904374373588708212064822170506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25963920909848600505226459223228705994478289 : Int) * 1 * (25445971617497494354832848259288682025000000 : Int) = (25963920909848600505226459223228705994478289 : Int) * 6361492904374373588708212064822170506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK) = N3.frac (25963920909848600505226459223228705994478289) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25445971617497494354832848259288682025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1121892037458 : Int)-1) * 25445971617497494354832848259288682025000000 < (25963920909848600505226459223228705994478289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7699877881300327753187775751489795856355263 rfl
  have hInt18 : (25963920909848600505226459223228705994478289 : Int) * 1099511627776 ≤ (1121892037458 : Int) * 25445971617497494354832848259288682025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17746093736197166601645072507798886168644736 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK)) = N3.frac (1121892037458) 1099511627776 := root129_rup_cert (1121892037458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P01LogUp = N3.frac (560946018729) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121892037458 : Int) * 549755813888 = (560946018729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P01LogArgument / pow2z q11EdgeS003G002082P01LogK)) = q11EdgeS003G002082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P01LogY_exact : logCoordinate q11EdgeS003G002082P01LogDown = q11EdgeS003G002082P01LogY := by
  have hBridge1 : q11EdgeS003G002082P01LogDown = N3.frac (1121892037457) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1121892037457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (22380409681 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P01LogDown - (1 : Rat)) = N3.frac (22380409681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1121892037457 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2221403665233 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P01LogDown + (1 : Rat)) = N3.frac (2221403665233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22380409681 : Int) * 1099511627776 * (2221403665233 : Int) = (22380409681 : Int) * 1099511627776 * (2221403665233 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P01LogDown - (1 : Rat)) / (q11EdgeS003G002082P01LogDown + (1 : Rat))) = N3.frac (22380409681) (2221403665233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P01LogDown = ((q11EdgeS003G002082P01LogDown - (1 : Rat)) / (q11EdgeS003G002082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P01LogDown = N3.frac (22380409681) (2221403665233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt23 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22380409681 : Int) * 2221403665233 = (22380409681 : Int) * 2221403665233 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P01LogDown = q11EdgeS003G002082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P01LogH0 : Rat := ((5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572 : Rat) / 5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285)
def q11EdgeS003G002082P01LogH1 : Rat := ((402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367 : Rat) / 1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565)
def q11EdgeS003G002082P01LogH2 : Rat := ((48958185599911762408883031372143386169141113399911462050164472104628506592 : Rat) / 244773179927708193549670267920932564540359072266747948886098303665966612085)
def q11EdgeS003G002082P01LogH3 : Rat := ((9921404245396578634888165184461731836825847202645 : Rat) / 69444346827055204091575519127890809143811240151671)
def q11EdgeS003G002082P01LogH4 : Rat := ((670191168242642891963988 : Rat) / 6031219631446296629154131)
def q11EdgeS003G002082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P01LogP1 : Rat := ((500882737489398521761 : Rat) / 4934634243910606332944289)
def q11EdgeS003G002082P01LogP2 : Rat := ((250883516714873711366318392815851990541121 : Rat) / 24350615121175201434708298914974699310167577715521)
def q11EdgeS003G002082P01LogP3 : Rat := ((125663222643113215372969895471521087018078083986770971883834081 : Rat) / 120161379237238567742565404252094168047085362749130811271357349072383609569)
def q11EdgeS003G002082P01LogP4 : Rat := ((62942538959222316918146667932874474738947227247796977975721779664773389654391936641 : Rat) / 592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441)
def q11EdgeS003G002082P01LogP5 : Rat := ((31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801 : Rat) / 2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449)
def q11EdgeS003G002082P01LogP6 : Rat := ((15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561 : Rat) / 14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761)
theorem q11EdgeS003G002082P01LogH6_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 6 0 = q11EdgeS003G002082P01LogH6 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P01LogH5_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 5 1 = q11EdgeS003G002082P01LogH5 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500882737489398521761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4934634243910606332944289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH6)) = q11EdgeS003G002082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 5 0 q11EdgeS003G002082P01LogH6 q11EdgeS003G002082P01LogH5 q11EdgeS003G002082P01LogH6_exact hBridge32
theorem q11EdgeS003G002082P01LogH4_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 4 2 = q11EdgeS003G002082P01LogH4 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH4 = N3.frac (670191168242642891963988) (6031219631446296629154131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54280976683016669662387179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500882737489398521761 : Int) * (1 : Int) * (54280976683016669662387179 : Int) = (500882737489398521761 : Int) * 4934634243910606332944289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH5) = N3.frac (500882737489398521761) (54280976683016669662387179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54280976683016669662387179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6031219631446296629154131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54280976683016669662387179 + (500882737489398521761 : Int) * 9) * (6031219631446296629154131 : Int) = (670191168242642891963988 : Int) * 9 * 54280976683016669662387179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH5)) = N3.frac (670191168242642891963988) (6031219631446296629154131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6031219631446296629154131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6031219631446296629154131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (670191168242642891963988 : Int) * 6031219631446296629154131 = (670191168242642891963988 : Int) * 6031219631446296629154131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH5)) = q11EdgeS003G002082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 4 1 q11EdgeS003G002082P01LogH5 q11EdgeS003G002082P01LogH4 q11EdgeS003G002082P01LogH5_exact hBridge32
theorem q11EdgeS003G002082P01LogH3_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 3 3 = q11EdgeS003G002082P01LogH3 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH3 = N3.frac (9921404245396578634888165184461731836825847202645) (69444346827055204091575519127890809143811240151671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P01LogH4 = N3.frac (670191168242642891963988) (6031219631446296629154131) := rfl
  have hInt19 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6031219631446296629154131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9920620975293600584510788446841544163401605735953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500882737489398521761 : Int) * (670191168242642891963988 : Int) * (9920620975293600584510788446841544163401605735953 : Int) = (111895728996864339625248231455381917748780956 : Int) * 4934634243910606332944289 * 6031219631446296629154131 := rfl
  have hBridge23 : ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH4) = N3.frac (111895728996864339625248231455381917748780956) (9920620975293600584510788446841544163401605735953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9920620975293600584510788446841544163401605735953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69444346827055204091575519127890809143811240151671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9920620975293600584510788446841544163401605735953 + (111895728996864339625248231455381917748780956 : Int) * 7) * (69444346827055204091575519127890809143811240151671 : Int) = (9921404245396578634888165184461731836825847202645 : Int) * 7 * 9920620975293600584510788446841544163401605735953 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH4)) = N3.frac (9921404245396578634888165184461731836825847202645) (69444346827055204091575519127890809143811240151671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69444346827055204091575519127890809143811240151671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69444346827055204091575519127890809143811240151671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9921404245396578634888165184461731836825847202645 : Int) * 69444346827055204091575519127890809143811240151671 = (9921404245396578634888165184461731836825847202645 : Int) * 69444346827055204091575519127890809143811240151671 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH4)) = q11EdgeS003G002082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 3 2 q11EdgeS003G002082P01LogH4 q11EdgeS003G002082P01LogH3 q11EdgeS003G002082P01LogH4_exact hBridge32
theorem q11EdgeS003G002082P01LogH2_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 2 4 = q11EdgeS003G002082P01LogH2 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH2 = N3.frac (48958185599911762408883031372143386169141113399911462050164472104628506592) (244773179927708193549670267920932564540359072266747948886098303665966612085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P01LogH3 = N3.frac (9921404245396578634888165184461731836825847202645) (69444346827055204091575519127890809143811240151671) := rfl
  have hInt19 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69444346827055204091575519127890809143811240151671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48954635985541638709934053584186512908071814453349589777219660733193322417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500882737489398521761 : Int) * (9921404245396578634888165184461731836825847202645 : Int) * (48954635985541638709934053584186512908071814453349589777219660733193322417 : Int) = (709922874024739789795557591374652213859789312374454588962274287036835 : Int) * 4934634243910606332944289 * 69444346827055204091575519127890809143811240151671 := rfl
  have hBridge23 : ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH3) = N3.frac (709922874024739789795557591374652213859789312374454588962274287036835) (48954635985541638709934053584186512908071814453349589777219660733193322417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48954635985541638709934053584186512908071814453349589777219660733193322417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (244773179927708193549670267920932564540359072266747948886098303665966612085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48954635985541638709934053584186512908071814453349589777219660733193322417 + (709922874024739789795557591374652213859789312374454588962274287036835 : Int) * 5) * (244773179927708193549670267920932564540359072266747948886098303665966612085 : Int) = (48958185599911762408883031372143386169141113399911462050164472104628506592 : Int) * 5 * 48954635985541638709934053584186512908071814453349589777219660733193322417 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH3)) = N3.frac (48958185599911762408883031372143386169141113399911462050164472104628506592) (244773179927708193549670267920932564540359072266747948886098303665966612085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (244773179927708193549670267920932564540359072266747948886098303665966612085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (244773179927708193549670267920932564540359072266747948886098303665966612085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48958185599911762408883031372143386169141113399911462050164472104628506592 : Int) * 244773179927708193549670267920932564540359072266747948886098303665966612085 = (48958185599911762408883031372143386169141113399911462050164472104628506592 : Int) * 244773179927708193549670267920932564540359072266747948886098303665966612085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH3)) = q11EdgeS003G002082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 2 3 q11EdgeS003G002082P01LogH3 q11EdgeS003G002082P01LogH2 q11EdgeS003G002082P01LogH3_exact hBridge32
theorem q11EdgeS003G002082P01LogH1_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 1 5 = q11EdgeS003G002082P01LogH1 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH1 = N3.frac (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367) (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P01LogH2 = N3.frac (48958185599911762408883031372143386169141113399911462050164472104628506592) (244773179927708193549670267920932564540359072266747948886098303665966612085) := rfl
  have hInt19 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244773179927708193549670267920932564540359072266747948886098303665966612085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500882737489398521761 : Int) * (48958185599911762408883031372143386169141113399911462050164472104628506592 : Int) * (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) = (24522310025797854174552539361479648829530906484285662282284350443557219824949613956185843948512 : Int) * 4934634243910606332944289 * 244773179927708193549670267920932564540359072266747948886098303665966612085 := rfl
  have hBridge23 : ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH2) = N3.frac (24522310025797854174552539361479648829530906484285662282284350443557219824949613956185843948512) (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 + (24522310025797854174552539361479648829530906484285662282284350443557219824949613956185843948512 : Int) * 3) * (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) = (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367 : Int) * 3 * 1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH2)) = N3.frac (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367) (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367 : Int) * 1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 = (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367 : Int) * 1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH2)) = q11EdgeS003G002082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 1 4 q11EdgeS003G002082P01LogH2 q11EdgeS003G002082P01LogH1 q11EdgeS003G002082P01LogH2_exact hBridge32
theorem q11EdgeS003G002082P01LogH0_exact : hsum (q11EdgeS003G002082P01LogY ^ 2) 0 6 = q11EdgeS003G002082P01LogH0 := by
  have hBridge1 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt2 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge6 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge8 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P01LogH0 = N3.frac (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572) (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P01LogH1 = N3.frac (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367) (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565) := rfl
  have hInt19 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (500882737489398521761 : Int) * (402646560864079505913827095885023211093638094160966015669066217427003521782402122144163075303659367 : Int) * (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) = (201678711646291859586756426969854101457388177419208315926200866875273591883008033858225272213456782646778099403680985287 : Int) * 4934634243910606332944289 * 1207866115662161124178957630036985194334425689763445190020351799229679893687731517590620668379132565 := rfl
  have hBridge23 : ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH1) = N3.frac (201678711646291859586756426969854101457388177419208315926200866875273591883008033858225272213456782646778099403680985287) (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 + (201678711646291859586756426969854101457388177419208315926200866875273591883008033858225272213456782646778099403680985287 : Int) * 1) * (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) = (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572 : Int) * 1 * 5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH1)) = N3.frac (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572) (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572 : Int) * 5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 = (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572 : Int) * 5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P01LogY ^ 2) * q11EdgeS003G002082P01LogH1)) = q11EdgeS003G002082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 0 5 q11EdgeS003G002082P01LogH1 q11EdgeS003G002082P01LogH0 q11EdgeS003G002082P01LogH1_exact hBridge32
theorem q11EdgeS003G002082P01LogP0_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P01LogP0 := by
  have hBridge1 : q11EdgeS003G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P01LogP1_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P01LogP1 := by
  have hBridge1 : q11EdgeS003G002082P01LogP1 = N3.frac (500882737489398521761) (4934634243910606332944289) := rfl
  have hBridge2 : q11EdgeS003G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt4 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge8 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge10 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (500882737489398521761 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 1 * 4934634243910606332944289 := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogP0 * (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (500882737489398521761 : Int) * 4934634243910606332944289 = (500882737489398521761 : Int) * 4934634243910606332944289 := rfl
  have hBridge19 : (q11EdgeS003G002082P01LogP0 * (q11EdgeS003G002082P01LogY ^ 2)) = q11EdgeS003G002082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 0 q11EdgeS003G002082P01LogP0 q11EdgeS003G002082P01LogP1 q11EdgeS003G002082P01LogP0_exact hBridge19
theorem q11EdgeS003G002082P01LogP2_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P01LogP2 := by
  have hBridge1 : q11EdgeS003G002082P01LogP2 = N3.frac (250883516714873711366318392815851990541121) (24350615121175201434708298914974699310167577715521) := rfl
  have hBridge2 : q11EdgeS003G002082P01LogP1 = N3.frac (500882737489398521761) (4934634243910606332944289) := rfl
  have hBridge3 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt4 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge8 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge10 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge9.trans hBridge8
  have hInt11 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24350615121175201434708298914974699310167577715521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500882737489398521761 : Int) * (500882737489398521761 : Int) * (24350615121175201434708298914974699310167577715521 : Int) = (250883516714873711366318392815851990541121 : Int) * 4934634243910606332944289 * 4934634243910606332944289 := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogP1 * (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (250883516714873711366318392815851990541121) (24350615121175201434708298914974699310167577715521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24350615121175201434708298914974699310167577715521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24350615121175201434708298914974699310167577715521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250883516714873711366318392815851990541121 : Int) * 24350615121175201434708298914974699310167577715521 = (250883516714873711366318392815851990541121 : Int) * 24350615121175201434708298914974699310167577715521 := rfl
  have hBridge19 : (q11EdgeS003G002082P01LogP1 * (q11EdgeS003G002082P01LogY ^ 2)) = q11EdgeS003G002082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 1 q11EdgeS003G002082P01LogP1 q11EdgeS003G002082P01LogP2 q11EdgeS003G002082P01LogP1_exact hBridge19
theorem q11EdgeS003G002082P01LogP3_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P01LogP3 := by
  have hBridge1 : q11EdgeS003G002082P01LogP3 = N3.frac (125663222643113215372969895471521087018078083986770971883834081) (120161379237238567742565404252094168047085362749130811271357349072383609569) := rfl
  have hBridge2 : q11EdgeS003G002082P01LogP2 = N3.frac (250883516714873711366318392815851990541121) (24350615121175201434708298914974699310167577715521) := rfl
  have hBridge3 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt4 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge8 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge10 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge9.trans hBridge8
  have hInt11 : (24350615121175201434708298914974699310167577715521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120161379237238567742565404252094168047085362749130811271357349072383609569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (250883516714873711366318392815851990541121 : Int) * (500882737489398521761 : Int) * (120161379237238567742565404252094168047085362749130811271357349072383609569 : Int) = (125663222643113215372969895471521087018078083986770971883834081 : Int) * 24350615121175201434708298914974699310167577715521 * 4934634243910606332944289 := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogP2 * (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (125663222643113215372969895471521087018078083986770971883834081) (120161379237238567742565404252094168047085362749130811271357349072383609569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120161379237238567742565404252094168047085362749130811271357349072383609569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120161379237238567742565404252094168047085362749130811271357349072383609569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125663222643113215372969895471521087018078083986770971883834081 : Int) * 120161379237238567742565404252094168047085362749130811271357349072383609569 = (125663222643113215372969895471521087018078083986770971883834081 : Int) * 120161379237238567742565404252094168047085362749130811271357349072383609569 := rfl
  have hBridge19 : (q11EdgeS003G002082P01LogP2 * (q11EdgeS003G002082P01LogY ^ 2)) = q11EdgeS003G002082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 2 q11EdgeS003G002082P01LogP2 q11EdgeS003G002082P01LogP3 q11EdgeS003G002082P01LogP2_exact hBridge19
theorem q11EdgeS003G002082P01LogP4_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P01LogP4 := by
  have hBridge1 : q11EdgeS003G002082P01LogP4 = N3.frac (62942538959222316918146667932874474738947227247796977975721779664773389654391936641) (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441) := rfl
  have hBridge2 : q11EdgeS003G002082P01LogP3 = N3.frac (125663222643113215372969895471521087018078083986770971883834081) (120161379237238567742565404252094168047085362749130811271357349072383609569) := rfl
  have hBridge3 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt4 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge8 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge10 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge9.trans hBridge8
  have hInt11 : (120161379237238567742565404252094168047085362749130811271357349072383609569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125663222643113215372969895471521087018078083986770971883834081 : Int) * (500882737489398521761 : Int) * (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 : Int) = (62942538959222316918146667932874474738947227247796977975721779664773389654391936641 : Int) * 120161379237238567742565404252094168047085362749130811271357349072383609569 * 4934634243910606332944289 := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogP3 * (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (62942538959222316918146667932874474738947227247796977975721779664773389654391936641) (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62942538959222316918146667932874474738947227247796977975721779664773389654391936641 : Int) * 592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 = (62942538959222316918146667932874474738947227247796977975721779664773389654391936641 : Int) * 592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 := rfl
  have hBridge19 : (q11EdgeS003G002082P01LogP3 * (q11EdgeS003G002082P01LogY ^ 2)) = q11EdgeS003G002082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 3 q11EdgeS003G002082P01LogP3 q11EdgeS003G002082P01LogP4 q11EdgeS003G002082P01LogP3_exact hBridge19
theorem q11EdgeS003G002082P01LogP5_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P01LogP5 := by
  have hBridge1 : q11EdgeS003G002082P01LogP5 = N3.frac (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801) (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449) := rfl
  have hBridge2 : q11EdgeS003G002082P01LogP4 = N3.frac (62942538959222316918146667932874474738947227247796977975721779664773389654391936641) (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441) := rfl
  have hBridge3 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt4 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge8 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge10 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge9.trans hBridge8
  have hInt11 : (592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62942538959222316918146667932874474738947227247796977975721779664773389654391936641 : Int) * (500882737489398521761 : Int) * (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 : Int) = (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801 : Int) * 592952456779606370051488291109065459036899884065691275100899974167297402355795472271759237204301441 * 4934634243910606332944289 := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogP4 * (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801) (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801 : Int) * 2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 = (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801 : Int) * 2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 := rfl
  have hBridge19 : (q11EdgeS003G002082P01LogP4 * (q11EdgeS003G002082P01LogY ^ 2)) = q11EdgeS003G002082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 4 q11EdgeS003G002082P01LogP4 q11EdgeS003G002082P01LogP5 q11EdgeS003G002082P01LogP4_exact hBridge19
theorem q11EdgeS003G002082P01LogP6_exact : (q11EdgeS003G002082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P01LogP6 := by
  have hBridge1 : q11EdgeS003G002082P01LogP6 = N3.frac (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561) (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761) := rfl
  have hBridge2 : q11EdgeS003G002082P01LogP5 = N3.frac (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801) (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449) := rfl
  have hBridge3 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hInt4 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge8 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge10 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge9.trans hBridge8
  have hInt11 : (2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31526831218428391011970261359550739706817757195247636937269826014163951009811564317383330890423371744801 : Int) * (500882737489398521761 : Int) * (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 : Int) = (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561 : Int) * 2926003498235569359995388165916724985369324104997866196908013826332302176278988384595382304480651614546598291151737015420449 * 4934634243910606332944289 := rfl
  have hBridge15 : (q11EdgeS003G002082P01LogP5 * (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561) (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561 : Int) * 14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 = (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561 : Int) * 14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 := rfl
  have hBridge19 : (q11EdgeS003G002082P01LogP5 * (q11EdgeS003G002082P01LogY ^ 2)) = q11EdgeS003G002082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01LogY ^ 2) 5 q11EdgeS003G002082P01LogP5 q11EdgeS003G002082P01LogP6 q11EdgeS003G002082P01LogP5_exact hBridge19
def q11EdgeS003G002082P01LogPositive : QI := ⟨((1546402448611 : Rat) / 1099511627776), ((1546402448613 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P01LogPositive_exact : logPos q11EdgeS003G002082P01LogArgument q11EdgeS003G002082P01LogK = q11EdgeS003G002082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P01LogArgument q11EdgeS003G002082P01LogK q11EdgeS003G002082P01LogDown q11EdgeS003G002082P01LogUp q11EdgeS003G002082P01LogY q11EdgeS003G002082P01LogH0 q11EdgeS003G002082P01LogP6 q11EdgeS003G002082P01LogPositive
    q11EdgeS003G002082P01LogDown_exact q11EdgeS003G002082P01LogUp_exact q11EdgeS003G002082P01LogY_exact q11EdgeS003G002082P01LogH0_exact q11EdgeS003G002082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01LogDown = N3.frac (1121892037457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P01LogUp = N3.frac (560946018729) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P01LogY = N3.frac (22380409681) (2221403665233) := rfl
  have hBridge7 : q11EdgeS003G002082P01LogH0 = N3.frac (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572) (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285) := rfl
  have hBridge8 : q11EdgeS003G002082P01LogP6 = N3.frac (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561) (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1121892037457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121892037456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2221403665233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2221403665232 rfl
  have hInt15 : (0 : Int) * 2221403665233 ≤ (22380409681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22380409681 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G002082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22380409681 : Int) * (5960579175117435728887229316627705935409339824284183683498917328580824151197229717394822178843911190118309963778867971656572 : Int) * (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) = (133400203875165252898683038355121724189656349701228583405361409333588934824413087707563972390671783387228055848715336096083577596073532 : Int) * 2221403665233 * 5960377496405789437027642560200736081307882436106764475182991127713948877605346709360963953571697733335663185679464290671285 := rfl
  have hBridge21 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0) = N3.frac (133400203875165252898683038355121724189656349701228583405361409333588934824413087707563972390671783387228055848715336096083577596073532) (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (133400203875165252898683038355121724189656349701228583405361409333588934824413087707563972390671783387228055848715336096083577596073532 : Int) * (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) = (266800407750330505797366076710243448379312699402457166810722818667177869648826175415127944781343566774456111697430672192167155192147064 : Int) * 1 * 13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) = N3.frac (266800407750330505797366076710243448379312699402457166810722818667177869648826175415127944781343566774456111697430672192167155192147064) (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32074307854927068538082365106097523122166011962836647134259691417698071286945137605655729436111884192183966201175529784890771985108255594587543860299766723287313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22380409681 : Int) * (15791245525052641922689265335269060360182405915747776686701622732916514887049830462039502238662282701659916403687984737114561 : Int) * (32074307854927068538082365106097523122166011962836647134259691417698071286945137605655729436111884192183966201175529784890771985108255594587543860299766723287313 : Int) = (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * 2221403665233 * 14438757060195467960145289969791992109279462182473050185475169243714359701103532569934157530669791835216903139290531130656110730629132096237428365761 := rfl
  have hBridge31 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) = N3.frac (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041) (32074307854927068538082365106097523122166011962836647134259691417698071286945137605655729436111884192183966201175529784890771985108255594587543860299766723287313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2221403665233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22380409681 : Int) * (22380409681 : Int) * (4934634243910606332944289 : Int) = (500882737489398521761 : Int) * 2221403665233 * 2221403665233 := rfl
  have hBridge36 : (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) = N3.frac (500882737489398521761) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G002082P01LogY ^ 2) = (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogY) := pow_two q11EdgeS003G002082P01LogY
  have hBridge38 : (q11EdgeS003G002082P01LogY ^ 2) = N3.frac (500882737489398521761) (4934634243910606332944289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4934634243910606332944289 - (500882737489398521761 : Int) * 1) * (4934634243910606332944289 : Int) = (4934133361173116934422528 : Int) * 1 * 4934634243910606332944289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2)) = N3.frac (4934133361173116934422528) (4934634243910606332944289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32074307854927068538082365106097523122166011962836647134259691417698071286945137605655729436111884192183966201175529784890771985108255594587543860299766723287313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4934634243910606332944289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32071052199831398873527765475494179767471491730398406952545365934364143166493544181626952255006807165299358333062855702353943730469043383408008900709127370571776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4934133361173116934422528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * 4934634243910606332944289 * (32071052199831398873527765475494179767471491730398406952545365934364143166493544181626952255006807165299358333062855702353943730469043383408008900709127370571776 : Int) = (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * 32074307854927068538082365106097523122166011962836647134259691417698071286945137605655729436111884192183966201175529784890771985108255594587543860299766723287313 * (4934133361173116934422528 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))) = N3.frac (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041) (32071052199831398873527765475494179767471491730398406952545365934364143166493544181626952255006807165299358333062855702353943730469043383408008900709127370571776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32071052199831398873527765475494179767471491730398406952545365934364143166493544181626952255006807165299358333062855702353943730469043383408008900709127370571776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * (16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 : Int) = (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * 1 * 32071052199831398873527765475494179767471491730398406952545365934364143166493544181626952255006807165299358333062855702353943730469043383408008900709127370571776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2)))) = N3.frac (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041) (16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G002082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G002082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G002082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G002082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((560946018729 : Int) * 1099511627776 - (1121892037457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G002082P01LogUp - q11EdgeS003G002082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1121892037457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1121892037457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1121892037457 : Int) = (1 : Int) * 1099511627776 * (1121892037457 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G002082P01LogUp - q11EdgeS003G002082P01LogDown) / q11EdgeS003G002082P01LogDown) = N3.frac (1) (1121892037457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((266800407750330505797366076710243448379312699402457166810722818667177869648826175415127944781343566774456111697430672192167155192147064 : Int) * 16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 - (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * 13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405) * (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) = (17771788700849201077663255654086233619891188880862411509589561885508313110109282708360839625963011342511121408845793099544954082229217144809966378225569848302937 : Int) * 13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 * 16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) = N3.frac (17771788700849201077663255654086233619891188880862411509589561885508313110109282708360839625963011342511121408845793099544954082229217144809966378225569848302937) (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G002082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17771788700849201077663255654086233619891188880862411509589561885508313110109282708360839625963011342511121408845793099544954082229217144809966378225569848302937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840) * (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 : Int) = (118295627235943538945951430351458951684594891101052818274406761538646617623817000198368571543276789811184361930667967930174312455577057153712638974422072012451996832107603100681 : Int) * 881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogK : Rat) * L2.lo)) = N3.frac (118295627235943538945951430351458951684594891101052818274406761538646617623817000198368571543276789811184361930667967930174312455577057153712638974422072012451996832107603100681) (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((266800407750330505797366076710243448379312699402457166810722818667177869648826175415127944781343566774456111697430672192167155192147064 : Int) * 16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 + (353414544223936075321181287464233389224799664282673211713283101370174447142910647202037578906578524265788427850749277713898961010465041 : Int) * 13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405) * (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) = (17771788700849201077663294529686098252859474210804032575262376613471384204162571169501990345152197062682313632979472823182623318956280727230514907111280999457447 : Int) * 13240404416688112939294040828367338983241839543901431544076174159483886041092503692252180917678163786286240447741147012797132988985934405 * 16035526099915699436763882737747089883735745865199203476272682967182071583246772090813476127503403582649679166531427851176971865234521691704004450354563685285888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) = N3.frac (17771788700849201077663294529686098252859474210804032575262376613471384204162571169501990345152197062682313632979472823182623318956280727230514907111280999457447) (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1121892037457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17771788700849201077663294529686098252859474210804032575262376613471384204162571169501990345152197062682313632979472823182623318956280727230514907111280999457447 : Int) * 1121892037457 + (1 : Int) * 881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840) * (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) = (17771788701635331922743980018872915862848192132188674627511094707650470880535131362632510315795409285097561252213590082693252098130311089392152050040616249254567 : Int) * 881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 * 1121892037457 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogUp - q11EdgeS003G002082P01LogDown) / q11EdgeS003G002082P01LogDown)) = N3.frac (17771788701635331922743980018872915862848192132188674627511094707650470880535131362632510315795409285097561252213590082693252098130311089392152050040616249254567) (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G002082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17771788701635331922743980018872915862848192132188674627511094707650470880535131362632510315795409285097561252213590082693252098130311089392152050040616249254567 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840) * (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 : Int) = (118295627236018510225748472457684672012067676130700496936242667077903101670067900827475255137407262268362088887740528371881900911179660208542394049589808427078983382394754628599 : Int) * 881953935495363469022013550576089943605466022585956191194997563195013937078572464994741187012687197045732354159228531814733452587898693043720244769501002690723840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogUp - q11EdgeS003G002082P01LogDown) / q11EdgeS003G002082P01LogDown)) + ((q11EdgeS003G002082P01LogK : Rat) * L2.hi)) = N3.frac (118295627236018510225748472457684672012067676130700496936242667077903101670067900827475255137407262268362088887740528371881900911179660208542394049589808427078983382394754628599) (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546402448611 : Int) * 84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 ≤ (118295627235943538945951430351458951684594891101052818274406761538646617623817000198368571543276789811184361930667967930174312455577057153712638974422072012451996832107603100681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58107251640675449939153934438134757804849862689009110557858913981642484937723650278501499582908462842229031268959663504632210823860626284154266972288220108226066015511124115456 rfl
  have hInt114 : (118295627235943538945951430351458951684594891101052818274406761538646617623817000198368571543276789811184361930667967930174312455577057153712638974422072012451996832107603100681 : Int) * 1099511627776 < ((1546402448611 : Int)+1) * 84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26002430012858816439440802669722940979545929565053178794081008655821460172461254296344881319638152476615988468210415899696464693021191823805503685203559475773933984488875884543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogK : Rat) * L2.lo))) = N3.frac (1546402448611) 1099511627776 := root129_rdn_cert (1546402448611 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546402448613 : Int)-1) * 84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 < (118295627236018510225748472457684672012067676130700496936242667077903101670067900827475255137407262268362088887740528371881900911179660208542394049589808427078983382394754628599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56429363873236892686812458268010699308497655689924769276790833800081160642650869047045009395778869025910218537845727931427527105632989433269597798624478288110922694996812365823 rfl
  have hInt118 : (118295627236018510225748472457684672012067676130700496936242667077903101670067900827475255137407262268362088887740528371881900911179660208542394049589808427078983382394754628599 : Int) * 1099511627776 ≤ (1546402448613 : Int) * 84109681653534266378594737107857698784395792254062289351939922637463945110184904574846380902546615318845019737170079404328675516881818107959770657491779584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27680317780297373691782278839846999475898136564137520075149088837382784467534035527801371506767746292934801199324351472901148411248828674690172858867301295889077305003187634176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogUp - q11EdgeS003G002082P01LogDown) / q11EdgeS003G002082P01LogDown)) + ((q11EdgeS003G002082P01LogK : Rat) * L2.hi))) = N3.frac (1546402448613) 1099511627776 := root129_rup_cert (1546402448613 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G002082P01LogPositive.lo = N3.frac (1546402448611) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G002082P01LogPositive.hi = N3.frac (1546402448613) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546402448611 : Int) * 1099511627776 = (1546402448611 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogK : Rat) * L2.lo))) = q11EdgeS003G002082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546402448613 : Int) * 1099511627776 = (1546402448613 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P01LogY * q11EdgeS003G002082P01LogP6) / ((1 : Rat) - (q11EdgeS003G002082P01LogY ^ 2))))) + ((q11EdgeS003G002082P01LogUp - q11EdgeS003G002082P01LogDown) / q11EdgeS003G002082P01LogDown)) + ((q11EdgeS003G002082P01LogK : Rat) * L2.hi))) = q11EdgeS003G002082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G002082P01LogValue : QI := ⟨((1546402448611 : Rat) / 1099511627776), ((1546402448613 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P01LogValue_exact : logI q11EdgeS003G002082P01LogArgument = q11EdgeS003G002082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P01LogArgument q11EdgeS003G002082P01LogK q11EdgeS003G002082P01LogPositive q11EdgeS003G002082P01LogValue q11EdgeS003G002082P01LogK_exact q11EdgeS003G002082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01LogArgument = N3.frac (25963920909848600505226459223228705994478289) (6361492904374373588708212064822170506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6361492904374373588708212064822170506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6361492904374373588708212064822170506249999 rfl
  have hInt7 : (0 : Int) * 6361492904374373588708212064822170506250000 < (25963920909848600505226459223228705994478289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25963920909848600505226459223228705994478288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P01LogPositive.lo = N3.frac (1546402448611) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P01LogPositive.hi = N3.frac (1546402448613) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082P01LogValue.lo = N3.frac (1546402448611) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P01LogValue.hi = N3.frac (1546402448613) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1546402448611 : Int) * 1099511627776 = (1546402448611 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P01LogPositive.lo = q11EdgeS003G002082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1546402448613 : Int) * 1099511627776 = (1546402448613 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082P01LogPositive.hi = q11EdgeS003G002082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P01AtanMagnitude : Rat := ((5066840553297632835767 : Rat) / 539488384775000000000)
def q11EdgeS003G002082P01AtanReduced : Rat := ((539488384775000000000 : Rat) / 5066840553297632835767)
def q11EdgeS003G002082P01AtanRatio : Rat := ((539488384775000000000 : Rat) / 5066840553297632835767)
def q11EdgeS003G002082P01AtanDown : Rat := ((117069749061 : Rat) / 1099511627776)
def q11EdgeS003G002082P01AtanUp : Rat := ((58534874531 : Rat) / 549755813888)
def q11EdgeS003G002082P01AtanIndex : Nat := 0
theorem q11EdgeS003G002082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P01AtanArgument = q11EdgeS003G002082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P01AtanArgument = N3.frac (5066840553297632835767) (539488384775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt5 : (0 : Int) * 539488384775000000000 ≤ (5066840553297632835767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5066840553297632835767 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P01AtanMagnitude = N3.frac (5066840553297632835767) (539488384775000000000) := rfl
  have hInt8 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5066840553297632835767 : Int) * 539488384775000000000 = (5066840553297632835767 : Int) * 539488384775000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P01AtanArgument = q11EdgeS003G002082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P01AtanMagnitude = q11EdgeS003G002082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P01AtanMagnitude = N3.frac (5066840553297632835767) (539488384775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt5 : (1 : Int) * 539488384775000000000 < (5066840553297632835767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4527352168522632835766 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (539488384775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 539488384775000000000 * (5066840553297632835767 : Int) = (539488384775000000000 : Int) * 1 * (5066840553297632835767 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P01AtanMagnitude) = N3.frac (539488384775000000000) (5066840553297632835767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P01AtanReduced = N3.frac (539488384775000000000) (5066840553297632835767) := rfl
  have hInt14 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (539488384775000000000 : Int) * 5066840553297632835767 = (539488384775000000000 : Int) * 5066840553297632835767 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P01AtanMagnitude) = q11EdgeS003G002082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P01AtanIndex_exact : atIdx q11EdgeS003G002082P01AtanReduced = q11EdgeS003G002082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P01AtanReduced = N3.frac (539488384775000000000) (5066840553297632835767) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5066840553297632835767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5066840553297632835766 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (539488384775000000000 : Int) * 8 < (1 : Int) * 5066840553297632835767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750933475097632835766 rfl
  have hBridge13 : q11EdgeS003G002082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082P01AtanIndex]
theorem q11EdgeS003G002082P01AtanRatio_exact : (q11EdgeS003G002082P01AtanReduced - (q11EdgeS003G002082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P01AtanReduced * ((q11EdgeS003G002082P01AtanIndex : Rat) / 4)) = q11EdgeS003G002082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P01AtanReduced = N3.frac (539488384775000000000) (5066840553297632835767) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((539488384775000000000 : Int) * 1 - (0 : Int) * 5066840553297632835767) * (5066840553297632835767 : Int) = (539488384775000000000 : Int) * 5066840553297632835767 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082P01AtanReduced - ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (539488384775000000000) (5066840553297632835767) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (539488384775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5066840553297632835767 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082P01AtanReduced * ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P01AtanReduced * ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (539488384775000000000 : Int) * 1 * (5066840553297632835767 : Int) = (539488384775000000000 : Int) * 5066840553297632835767 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P01AtanReduced - ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P01AtanReduced * ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (539488384775000000000) (5066840553297632835767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P01AtanRatio = N3.frac (539488384775000000000) (5066840553297632835767) := rfl
  have hInt35 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5066840553297632835767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (539488384775000000000 : Int) * 5066840553297632835767 = (539488384775000000000 : Int) * 5066840553297632835767 := rfl
  have hBridge38 : ((q11EdgeS003G002082P01AtanReduced - ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P01AtanReduced * ((q11EdgeS003G002082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P01AtanDown_exact : rdn q11EdgeS003G002082P01AtanRatio = q11EdgeS003G002082P01AtanDown := by
  have hBridge1 : q11EdgeS003G002082P01AtanRatio = N3.frac (539488384775000000000) (5066840553297632835767) := rfl
  have hInt2 : 0 < (5066840553297632835767 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117069749061 : Int) * 5066840553297632835767 ≤ (539488384775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3552993381843484535213 rfl
  have hInt4 : (539488384775000000000 : Int) * 1099511627776 < ((117069749061 : Int)+1) * 5066840553297632835767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1513847171454148300553 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P01AtanRatio) = N3.frac (117069749061) 1099511627776 := root129_rdn_cert (117069749061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117069749061 : Int) * 1099511627776 = (117069749061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P01AtanRatio) = q11EdgeS003G002082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P01AtanUp_exact : rup q11EdgeS003G002082P01AtanRatio = q11EdgeS003G002082P01AtanUp := by
  have hBridge1 : q11EdgeS003G002082P01AtanRatio = N3.frac (539488384775000000000) (5066840553297632835767) := rfl
  have hInt2 : 0 < (5066840553297632835767 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117069749062 : Int)-1) * 5066840553297632835767 < (539488384775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3552993381843484535212 rfl
  have hInt4 : (539488384775000000000 : Int) * 1099511627776 ≤ (117069749062 : Int) * 5066840553297632835767 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513847171454148300554 rfl
  have hBridge5 : (rup q11EdgeS003G002082P01AtanRatio) = N3.frac (117069749062) 1099511627776 := root129_rup_cert (117069749062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P01AtanUp = N3.frac (58534874531) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117069749062 : Int) * 549755813888 = (58534874531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P01AtanRatio) = q11EdgeS003G002082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P01AtanH0 : Rat := ((990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G002082P01AtanH1 : Rat := ((816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G002082P01AtanH2 : Rat := ((134955178239481717086225252433586027557281923582648007309636798243538443077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G002082P01AtanH3 : Rat := ((15936078235334853376920614605045074677999977971735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G002082P01AtanH4 : Rat := ((13174836080454071328332447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G002082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P01AtanP1 : Rat := ((13705326145205510381721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G002082P01AtanP2 : Rat := ((187835964746453734640381737308085111130921841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G002082P01AtanP3 : Rat := ((2574353158649472906215692003096031684963195343576905398550526068361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G002082P01AtanP4 : Rat := ((35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G002082P01AtanP5 : Rat := ((483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G002082P01AtanP6 : Rat := ((6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G002082P01AtanH6_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 6 0 = q11EdgeS003G002082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P01AtanH5_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 5 1 = q11EdgeS003G002082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13705326145205510381721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH6)) = q11EdgeS003G002082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P01AtanDown ^ 2) 5 0 q11EdgeS003G002082P01AtanH6 q11EdgeS003G002082P01AtanH5 q11EdgeS003G002082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb7fa48b32433dd8 : q11EdgeS003G002082P01AtanH4 = N3.frac (13174836080454071328332447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanH4_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 4 2 = q11EdgeS003G002082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH4 = N3.frac (13174836080454071328332447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb7fa48b32433dd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13705326145205510381721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13705326145205510381721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH5) = N3.frac (-13705326145205510381721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13705326145205510381721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13174836080454071328332447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH5)) = N3.frac (13174836080454071328332447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13174836080454071328332447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13174836080454071328332447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH5)) = q11EdgeS003G002082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P01AtanDown ^ 2) 4 1 q11EdgeS003G002082P01AtanH5 q11EdgeS003G002082P01AtanH4 q11EdgeS003G002082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6bea696c967adbb1 : q11EdgeS003G002082P01AtanH3 = N3.frac (15936078235334853376920614605045074677999977971735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanH3_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 3 3 = q11EdgeS003G002082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH3 = N3.frac (15936078235334853376920614605045074677999977971735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bea696c967adbb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P01AtanH4 = N3.frac (13174836080454071328332447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb7fa48b32433dd8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13705326145205510381721 : Int) * (13174836080454071328332447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20062825043582674759988364976291219745040000143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH4) = N3.frac (-20062825043582674759988364976291219745040000143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20062825043582674759988364976291219745040000143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15936078235334853376920614605045074677999977971735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH4)) = N3.frac (15936078235334853376920614605045074677999977971735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15936078235334853376920614605045074677999977971735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15936078235334853376920614605045074677999977971735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH4)) = q11EdgeS003G002082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P01AtanDown ^ 2) 3 2 q11EdgeS003G002082P01AtanH4 q11EdgeS003G002082P01AtanH3 q11EdgeS003G002082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e1404ad9aa6ba678 : q11EdgeS003G002082P01AtanH2 = N3.frac (134955178239481717086225252433586027557281923582648007309636798243538443077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanH2_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 2 4 = q11EdgeS003G002082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH2 = N3.frac (134955178239481717086225252433586027557281923582648007309636798243538443077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1404ad9aa6ba678
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P01AtanH3 = N3.frac (15936078235334853376920614605045074677999977971735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6bea696c967adbb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13705326145205510381721 : Int) * (15936078235334853376920614605045074677999977971735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-218409149690775258337731024723739632286867295354930493145375851198655935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH3) = N3.frac (-218409149690775258337731024723739632286867295354930493145375851198655935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-218409149690775258337731024723739632286867295354930493145375851198655935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134955178239481717086225252433586027557281923582648007309636798243538443077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH3)) = N3.frac (134955178239481717086225252433586027557281923582648007309636798243538443077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134955178239481717086225252433586027557281923582648007309636798243538443077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134955178239481717086225252433586027557281923582648007309636798243538443077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH3)) = q11EdgeS003G002082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P01AtanDown ^ 2) 2 3 q11EdgeS003G002082P01AtanH3 q11EdgeS003G002082P01AtanH2 q11EdgeS003G002082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3c6caf8ff94241b4 : q11EdgeS003G002082P01AtanH1 = N3.frac (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanH1_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 1 5 = q11EdgeS003G002082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH1 = N3.frac (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c6caf8ff94241b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P01AtanH2 = N3.frac (134955178239481717086225252433586027557281923582648007309636798243538443077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1404ad9aa6ba678
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13705326145205510381721 : Int) * (134955178239481717086225252433586027557281923582648007309636798243538443077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1849604732756438538626557651968842139086122281137346836221599465295440957864700195923492299795517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH2) = N3.frac (-1849604732756438538626557651968842139086122281137346836221599465295440957864700195923492299795517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1849604732756438538626557651968842139086122281137346836221599465295440957864700195923492299795517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH2)) = N3.frac (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH2)) = q11EdgeS003G002082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P01AtanDown ^ 2) 1 4 q11EdgeS003G002082P01AtanH2 q11EdgeS003G002082P01AtanH1 q11EdgeS003G002082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d10df5f1695b450f : q11EdgeS003G002082P01AtanH0 = N3.frac (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanH0_exact : hsum (-q11EdgeS003G002082P01AtanDown ^ 2) 0 6 = q11EdgeS003G002082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge8 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (-13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P01AtanH0 = N3.frac (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d10df5f1695b450f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P01AtanH1 = N3.frac (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c6caf8ff94241b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13705326145205510381721 : Int) * (816806194631281066106203683919371037704782874263899275920946220615668271551952511171069926571195209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3731531764948639060999859562886065903073195963180736062707770225875755173455390914423806425971020999716023024361598791563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH1) = N3.frac (-3731531764948639060999859562886065903073195963180736062707770225875755173455390914423806425971020999716023024361598791563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3731531764948639060999859562886065903073195963180736062707770225875755173455390914423806425971020999716023024361598791563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH1)) = N3.frac (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P01AtanDown ^ 2)) * q11EdgeS003G002082P01AtanH1)) = q11EdgeS003G002082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P01AtanDown ^ 2) 0 5 q11EdgeS003G002082P01AtanH1 q11EdgeS003G002082P01AtanH0 q11EdgeS003G002082P01AtanH1_exact hBridge33
theorem q11EdgeS003G002082P01AtanP0_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23d52e3be99be08a : q11EdgeS003G002082P01AtanP1 = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanP1_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP1 = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23d52e3be99be08a
  have hBridge2 : q11EdgeS003G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge10 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13705326145205510381721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01AtanP0 * (q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13705326145205510381721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13705326145205510381721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P01AtanP0 * (q11EdgeS003G002082P01AtanDown ^ 2)) = q11EdgeS003G002082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01AtanDown ^ 2) 0 q11EdgeS003G002082P01AtanP0 q11EdgeS003G002082P01AtanP1 q11EdgeS003G002082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c53306075d383301 : q11EdgeS003G002082P01AtanP2 = N3.frac (187835964746453734640381737308085111130921841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanP2_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP2 = N3.frac (187835964746453734640381737308085111130921841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c53306075d383301
  have hBridge2 : q11EdgeS003G002082P01AtanP1 = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23d52e3be99be08a
  have hBridge3 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge10 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13705326145205510381721 : Int) * (13705326145205510381721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (187835964746453734640381737308085111130921841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01AtanP1 * (q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (187835964746453734640381737308085111130921841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187835964746453734640381737308085111130921841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (187835964746453734640381737308085111130921841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P01AtanP1 * (q11EdgeS003G002082P01AtanDown ^ 2)) = q11EdgeS003G002082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01AtanDown ^ 2) 1 q11EdgeS003G002082P01AtanP1 q11EdgeS003G002082P01AtanP2 q11EdgeS003G002082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d594f7e997e73224 : q11EdgeS003G002082P01AtanP3 = N3.frac (2574353158649472906215692003096031684963195343576905398550526068361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanP3_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP3 = N3.frac (2574353158649472906215692003096031684963195343576905398550526068361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d594f7e997e73224
  have hBridge2 : q11EdgeS003G002082P01AtanP2 = N3.frac (187835964746453734640381737308085111130921841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c53306075d383301
  have hBridge3 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge10 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187835964746453734640381737308085111130921841 : Int) * (13705326145205510381721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2574353158649472906215692003096031684963195343576905398550526068361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01AtanP2 * (q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (2574353158649472906215692003096031684963195343576905398550526068361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2574353158649472906215692003096031684963195343576905398550526068361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2574353158649472906215692003096031684963195343576905398550526068361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P01AtanP2 * (q11EdgeS003G002082P01AtanDown ^ 2)) = q11EdgeS003G002082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01AtanDown ^ 2) 2 q11EdgeS003G002082P01AtanP2 q11EdgeS003G002082P01AtanP3 q11EdgeS003G002082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6e19456426b2320b : q11EdgeS003G002082P01AtanP4 = N3.frac (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanP4_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP4 = N3.frac (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e19456426b2320b
  have hBridge2 : q11EdgeS003G002082P01AtanP3 = N3.frac (2574353158649472906215692003096031684963195343576905398550526068361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d594f7e997e73224
  have hBridge3 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge10 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2574353158649472906215692003096031684963195343576905398550526068361 : Int) * (13705326145205510381721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01AtanP3 * (q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P01AtanP3 * (q11EdgeS003G002082P01AtanDown ^ 2)) = q11EdgeS003G002082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01AtanDown ^ 2) 3 q11EdgeS003G002082P01AtanP3 q11EdgeS003G002082P01AtanP4 q11EdgeS003G002082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0eed475e30a84a67 : q11EdgeS003G002082P01AtanP5 = N3.frac (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanP5_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP5 = N3.frac (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0eed475e30a84a67
  have hBridge2 : q11EdgeS003G002082P01AtanP4 = N3.frac (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e19456426b2320b
  have hBridge3 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge10 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35282349652231010212345771869091298094790917090463916467840549602188094850759230450829281 : Int) * (13705326145205510381721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01AtanP4 * (q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P01AtanP4 * (q11EdgeS003G002082P01AtanDown ^ 2)) = q11EdgeS003G002082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01AtanDown ^ 2) 4 q11EdgeS003G002082P01AtanP4 q11EdgeS003G002082P01AtanP5 q11EdgeS003G002082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c2cfe91b46ced2c : q11EdgeS003G002082P01AtanP6 = N3.frac (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanP6_exact : (q11EdgeS003G002082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P01AtanP6 = N3.frac (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c2cfe91b46ced2c
  have hBridge2 : q11EdgeS003G002082P01AtanP5 = N3.frac (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0eed475e30a84a67
  have hBridge3 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117069749061 : Int) * (117069749061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13705326145205510381721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P01AtanDown ^ 2) = (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanDown) := pow_two q11EdgeS003G002082P01AtanDown
  have hBridge10 : (q11EdgeS003G002082P01AtanDown ^ 2) = N3.frac (13705326145205510381721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483556109153004210988068295485675114014183980621322325958736038316320414935158464267451965797465877459313972601 : Int) * (13705326145205510381721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P01AtanP5 * (q11EdgeS003G002082P01AtanDown ^ 2)) = N3.frac (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P01AtanP5 * (q11EdgeS003G002082P01AtanDown ^ 2)) = q11EdgeS003G002082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P01AtanDown ^ 2) 5 q11EdgeS003G002082P01AtanP5 q11EdgeS003G002082P01AtanP6 q11EdgeS003G002082P01AtanP5_exact hBridge19
def q11EdgeS003G002082P01AtanSeries : QI := ⟨((1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Rat) / (5005 * 2 ^ 520)), ((1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G002082P01AtanShifted : QI := ⟨((1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Rat) / (5005 * 2 ^ 520)), ((1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G002082P01AtanPositive : QI := ⟨((479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423 : Rat) / (95462799072265625 * 2 ^ 520)), ((479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G002082P01AtanValue : QI := ⟨((1610478490049 : Rat) / 1099511627776), ((1610478490051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9e015ee90f5c85e1 : q11EdgeS003G002082P01AtanSeries.lo = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4049f5c643320e40 : q11EdgeS003G002082P01AtanSeries.hi = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanSeries_exact : atser q11EdgeS003G002082P01AtanRatio = q11EdgeS003G002082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P01AtanRatio q11EdgeS003G002082P01AtanDown q11EdgeS003G002082P01AtanUp q11EdgeS003G002082P01AtanH0 q11EdgeS003G002082P01AtanP6 q11EdgeS003G002082P01AtanSeries
    q11EdgeS003G002082P01AtanDown_exact q11EdgeS003G002082P01AtanUp_exact q11EdgeS003G002082P01AtanH0_exact q11EdgeS003G002082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01AtanDown = N3.frac (117069749061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P01AtanUp = N3.frac (58534874531) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P01AtanH0 = N3.frac (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d10df5f1695b450f
  have hBridge7 : q11EdgeS003G002082P01AtanP6 = N3.frac (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c2cfe91b46ced2c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (117069749061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117069749061 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (117069749061 : Int) * (990434671298511167956529021658273505713863534276070316377096082042273579303028469017989654586882044103106698185146186158197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (115949938430230721455576876722097913408426753626498124235457516972575236322915826145275061957180348525557435967043328131141314438203017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanH0) = N3.frac (115949938430230721455576876722097913408426753626498124235457516972575236322915826145275061957180348525557435967043328131141314438203017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (117069749061 : Int) * (6627294185448518218725424130559486951056130524218027364900288435049947393537142070660227224830883057215571011103434777301020445226321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) = N3.frac (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) / (13 : Rat)) = N3.frac (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((115949938430230721455576876722097913408426753626498124235457516972575236322915826145275061957180348525557435967043328131141314438203017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanH0) - ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) / (13 : Rat))) = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((115949938430230721455576876722097913408426753626498124235457516972575236322915826145275061957180348525557435967043328131141314438203017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (775855667243882425600472114225393238893045189395866846861307846377817738362644235395298731804191907671263403651705154093810882381875894822234581 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1822273366563720739802122989068706245556743125878342858821850197975491008098813280084107032919809618154871628856026867771695833597483318722593983440001912842581 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanH0) + ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) / (13 : Rat))) = N3.frac (1822273366563720739802122989068706245556743125878342858821850197975491008098813280084107032919809618154871628856026867771695833597483318722593983440001912842581) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58534874531 : Int) * 1099511627776 - (117069749061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G002082P01AtanUp - q11EdgeS003G002082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1822273366563720739802122989068706245556743125878342858821850197975491008098813280084107032919809618154871628856026867771695833597483318722593983440001912842581 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanH0) + ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P01AtanUp - q11EdgeS003G002082P01AtanDown)) = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082P01AtanSeries.lo = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e015ee90f5c85e1
  have hBridge52 : q11EdgeS003G002082P01AtanSeries.hi = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4049f5c643320e40
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanH0) - ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) / (13 : Rat))) = q11EdgeS003G002082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanH0) + ((q11EdgeS003G002082P01AtanDown * q11EdgeS003G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P01AtanUp - q11EdgeS003G002082P01AtanDown)) = q11EdgeS003G002082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9a676e24f84eef66 : q11EdgeS003G002082P01AtanShifted.lo = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46d54adba874114c : q11EdgeS003G002082P01AtanShifted.hi = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanShifted_exact : atanS q11EdgeS003G002082P01AtanReduced = q11EdgeS003G002082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P01AtanReduced q11EdgeS003G002082P01AtanRatio q11EdgeS003G002082P01AtanIndex q11EdgeS003G002082P01AtanSeries q11EdgeS003G002082P01AtanShifted
    q11EdgeS003G002082P01AtanIndex_exact q11EdgeS003G002082P01AtanRatio_exact q11EdgeS003G002082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01AtanSeries.lo = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e015ee90f5c85e1
  have hBridge5 : q11EdgeS003G002082P01AtanSeries.hi = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4049f5c643320e40
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082P01AtanSeries.lo) = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082P01AtanSeries.hi) = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082P01AtanShifted.lo = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a676e24f84eef66
  have hBridge17 : q11EdgeS003G002082P01AtanShifted.hi = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46d54adba874114c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082P01AtanSeries.lo) = q11EdgeS003G002082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082P01AtanSeries.hi) = q11EdgeS003G002082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8587b8fe3695826a : q11EdgeS003G002082P01AtanPositive.lo = N3.frac (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8e5de7f2e9bd463 : q11EdgeS003G002082P01AtanPositive.hi = N3.frac (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P01AtanPositive_exact : atanP q11EdgeS003G002082P01AtanMagnitude = q11EdgeS003G002082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P01AtanMagnitude q11EdgeS003G002082P01AtanReduced q11EdgeS003G002082P01AtanShifted q11EdgeS003G002082P01AtanPositive
    q11EdgeS003G002082P01AtanReduced_exact q11EdgeS003G002082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01AtanMagnitude = N3.frac (5066840553297632835767) (539488384775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt7 : (1 : Int) * 539488384775000000000 < (5066840553297632835767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4527352168522632835766 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P01AtanShifted.lo = N3.frac (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a676e24f84eef66
  have hBridge24 : q11EdgeS003G002082P01AtanShifted.hi = N3.frac (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46d54adba874114c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1822273366579345091296454530186771139691857923238614592525888378585541088681738265636899959848511750200704406171681801561958473745075035840868821307959895173461 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P01AtanShifted.hi) = N3.frac (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1822273366563123330938345199600993882028789573084395214026015380503407801057102360425567796858555238131382401087119994950884020628831084343159939000988792215211 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P01AtanShifted.lo) = N3.frac (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P01AtanPositive.lo = N3.frac (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8587b8fe3695826a
  have hBridge46 : q11EdgeS003G002082P01AtanPositive.hi = N3.frac (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e5de7f2e9bd463
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P01AtanShifted.hi) = q11EdgeS003G002082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P01AtanShifted.lo) = q11EdgeS003G002082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P01AtanValue_exact : atanI q11EdgeS003G002082P01AtanArgument = q11EdgeS003G002082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P01AtanArgument q11EdgeS003G002082P01AtanMagnitude q11EdgeS003G002082P01AtanPositive q11EdgeS003G002082P01AtanValue
    q11EdgeS003G002082P01AtanMagnitude_exact q11EdgeS003G002082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01AtanArgument = N3.frac (5066840553297632835767) (539488384775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (539488384775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539488384774999999999 rfl
  have hInt7 : (0 : Int) * 539488384775000000000 ≤ (5066840553297632835767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5066840553297632835767 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P01AtanPositive.lo = N3.frac (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8587b8fe3695826a
  have hBridge10 : q11EdgeS003G002082P01AtanPositive.hi = N3.frac (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e5de7f2e9bd463
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1610478490049 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314014410021403520925715778665426009127685925254151103980187461625635716888754028698692400782896608393514329583172339776198351997085265732910114080780875768901416527748661248 rfl
  have hInt13 : (479940071155564699102540047428650199607225308129771141244897624126987017001105695957872849069207435275011267639647826828819653902251699435272583550963597573472848324098687423 : Int) * 1099511627776 < ((1610478490049 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13651989829000280262604509987016666009199943554759681447090004320787276131353894245122935458926397737289427497996423331824295383157862111728071530915661831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P01AtanPositive.lo) = N3.frac (1610478490049) 1099511627776 := root129_rdn_cert (1610478490049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1610478490051 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326542983757661791638730796316514119094481973334323621460417299658559633999982555842873599808845309049698090285112024302209824737406507095182471175562387647319828135344603135 rfl
  have hInt17 : (479940071155874104628586897848804037034779999137437258171681315671999994535584534482584291483914994544372869137075543212376551508386683561056472771808201254349672369832951361 : Int) * 1099511627776 ≤ (1610478490051 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1123416092742009549589492335928556042403895474587163966860166287863359020125367100941736432977697081105666796056738805812822642836620749455714436134149952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G002082P01AtanPositive.hi) = N3.frac (1610478490051) 1099511627776 := root129_rup_cert (1610478490051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P01AtanValue.lo = N3.frac (1610478490049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G002082P01AtanValue.hi = N3.frac (1610478490051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610478490049 : Int) * 1099511627776 = (1610478490049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P01AtanPositive.lo) = q11EdgeS003G002082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610478490051 : Int) * 1099511627776 = (1610478490051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P01AtanPositive.hi) = q11EdgeS003G002082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P01 : EV := ⟨⟨((-77762304931 : Rat) / 274877906944), ((-38881152465 : Rat) / 137438953472)⟩, ⟨((1546402448611 : Rat) / 2199023255552), ((1546402448613 : Rat) / 2199023255552)⟩, ⟨((1610478490049 : Rat) / 1099511627776), ((1610478490051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G002082P01AtU_exact : edge q11EdgeS003G002082P01U q11EdgeS003G002082Y = q11EdgeS003G002082P01 := by
  refine q11Edge082_exact q11EdgeS003G002082P01U q11EdgeS003G002082Y q11EdgeS003G002082P01LogArgument q11EdgeS003G002082P01AtanArgument q11EdgeS003G002082P01LogValue q11EdgeS003G002082P01AtanValue q11EdgeS003G002082P01
    q11EdgeS003G002082P01LogArgument_exact q11EdgeS003G002082P01AtanArgument_exact q11EdgeS003G002082P01LogValue_exact q11EdgeS003G002082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P01U = N3.frac (5066840553297632835767) (2522200012761552102500) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (2522200012761552102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2522200012761552102499 rfl
  have hInt18 : (0 : Int) * 2522200012761552102500 ≤ (5066840553297632835767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5066840553297632835767 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P01LogValue.lo = N3.frac (1546402448611) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P01LogValue.hi = N3.frac (1546402448613) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1546402448611 : Int) * (2199023255552 : Int) = (1546402448611 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) = N3.frac (1546402448611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1546402448613 : Int) * (2199023255552 : Int) = (1546402448613 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) = N3.frac (1546402448613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P01AtanValue.lo = N3.frac (1610478490049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G002082P01AtanValue.hi = N3.frac (1610478490051) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1546402448611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652620806941 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) - (1 : Rat)) = N3.frac (-652620806941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5066840553297632835767 : Int) * (-652620806941 : Int) * (5546376483216204250336020398080000 : Int) = (-3306725570534484059823397666658747 : Int) * 2522200012761552102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3306725570534484059823397666658747) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (1610478490049 : Int) * (8666213255025319141150031872 : Int) = (2715107622848174751887421875 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.lo) = N3.frac (2715107622848174751887421875) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3306725570534484059823397666658747 : Int) * 8666213255025319141150031872 + (2715107622848174751887421875 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (-1569056691911652218615447666658747 : Int) * 5546376483216204250336020398080000 * 8666213255025319141150031872 := rfl
  have hBridge57 : ((q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.lo)) = N3.frac (-1569056691911652218615447666658747) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1546402448613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652620806939 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) - (1 : Rat)) = N3.frac (-652620806939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2522200012761552102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5066840553297632835767 : Int) * (-652620806939 : Int) * (5546376483216204250336020398080000 : Int) = (-3306725570524350378716802400987213 : Int) * 2522200012761552102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3306725570524350378716802400987213) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (1610478490051 : Int) * (8666213255025319141150031872 : Int) = (2715107622851546554292265625 : Int) * 1008880005104620841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.hi) = N3.frac (2715107622851546554292265625) (8666213255025319141150031872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8666213255025319141150031872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3306725570524350378716802400987213 : Int) * 8666213255025319141150031872 + (2715107622851546554292265625 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (-1569056691899360583969752400987213 : Int) * 5546376483216204250336020398080000 * 8666213255025319141150031872 := rfl
  have hBridge77 : ((q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.hi)) = N3.frac (-1569056691899360583969752400987213) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-311049219724 : Int) * 5546376483216204250336020398080000 ≤ (-1569056691911652218615447666658747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3337049988558836687231910651363328 rfl
  have hInt80 : (-1569056691911652218615447666658747 : Int) * 1099511627776 < ((-311049219724 : Int)+1) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2209326494657367563104109746716671 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.lo))) = N3.frac (-311049219724) 1099511627776 := root129_rdn_cert (-311049219724 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-311049219720 : Int)-1) * 5546376483216204250336020398080000 < (-1569056691899360583969752400987213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212715756226502525988971544051711 rfl
  have hInt84 : (-1569056691899360583969752400987213 : Int) * 1099511627776 ≤ (-311049219720 : Int) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5333660726989701724347048854028288 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.hi))) = N3.frac (-311049219720) 1099511627776 := root129_rup_cert (-311049219720 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P01.g.lo = N3.frac (-77762304931) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-311049219724 : Int) * 274877906944 = (-77762304931 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.lo))) = q11EdgeS003G002082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P01.g.hi = N3.frac (-38881152465) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-311049219720 : Int) * 137438953472 = (-38881152465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P01AtanValue.hi))) = q11EdgeS003G002082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P01.l.lo = N3.frac (1546402448611) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1546402448611 : Int) * 2199023255552 = (1546402448611 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.lo) = q11EdgeS003G002082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P01.l.hi = N3.frac (1546402448613) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1546402448613 : Int) * 2199023255552 = (1546402448613 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P01LogValue.hi) = q11EdgeS003G002082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P01.a.lo = N3.frac (1610478490049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1610478490049 : Int) * 1099511627776 = (1610478490049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G002082P01AtanValue.lo = q11EdgeS003G002082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P01.a.hi = N3.frac (1610478490051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1610478490051 : Int) * 1099511627776 = (1610478490051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G002082P01AtanValue.hi = q11EdgeS003G002082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P01_exact : edge (q11EdgeS003G002082X - pinnedEdge 1) q11EdgeS003G002082Y = q11EdgeS003G002082P01 := by
  rw [q11EdgeS003G002082P01U_exact]
  exact q11EdgeS003G002082P01AtU_exact

end Li2Lean.P0.Q11Data
end
