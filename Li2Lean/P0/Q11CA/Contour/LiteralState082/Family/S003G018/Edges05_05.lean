/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082P05U : Rat := ((3784427442991343689613 : Rat) / 2542989228451674122500)
def q11EdgeS003G018082P05LogArgument : Rat := ((14885490603574560556338322430827516084089769 : Rat) / 6466794216021240840371714372936145006250000)
def q11EdgeS003G018082P05AtanArgument : Rat := ((3784427442991343689613 : Rat) / 750732663675000000000)
theorem q11EdgeS003G018082P05U_exact : q11EdgeS003G018082X - pinnedEdge 5 = q11EdgeS003G018082P05U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (28 : Int) * 5085978456903348245000) * (2542989228451674122500 : Int) = (3784427442991343689613 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 5) = N3.frac (3784427442991343689613) (2542989228451674122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P05U = N3.frac (3784427442991343689613) (2542989228451674122500) := rfl
  have hInt9 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3784427442991343689613 : Int) * 2542989228451674122500 = (3784427442991343689613 : Int) * 2542989228451674122500 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 5) = q11EdgeS003G018082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P05LogArgument_exact : q11EdgeS003G018082P05U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P05LogArgument := by
  have hBridge1 : q11EdgeS003G018082P05U = N3.frac (3784427442991343689613) (2542989228451674122500) := rfl
  have hInt2 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3784427442991343689613 : Int) * (3784427442991343689613 : Int) * (6466794216021240840371714372936145006250000 : Int) = (14321891071265999891832697430827516084089769 : Int) * 2542989228451674122500 * 2542989228451674122500 := rfl
  have hBridge6 : (q11EdgeS003G018082P05U * q11EdgeS003G018082P05U) = N3.frac (14321891071265999891832697430827516084089769) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05U ^ 2) = (q11EdgeS003G018082P05U * q11EdgeS003G018082P05U) := pow_two q11EdgeS003G018082P05U
  have hBridge8 : (q11EdgeS003G018082P05U ^ 2) = N3.frac (14321891071265999891832697430827516084089769) (6466794216021240840371714372936145006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14321891071265999891832697430827516084089769 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 6466794216021240840371714372936145006250000) * (6466794216021240840371714372936145006250000 : Int) = (14885490603574560556338322430827516084089769 : Int) * 6466794216021240840371714372936145006250000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P05U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (14885490603574560556338322430827516084089769) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P05LogArgument = N3.frac (14885490603574560556338322430827516084089769) (6466794216021240840371714372936145006250000) := rfl
  have hInt23 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14885490603574560556338322430827516084089769 : Int) * 6466794216021240840371714372936145006250000 = (14885490603574560556338322430827516084089769 : Int) * 6466794216021240840371714372936145006250000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P05U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P05AtanArgument_exact : q11EdgeS003G018082P05U / q11EdgeS003G018082Y = q11EdgeS003G018082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P05U = N3.frac (3784427442991343689613) (2542989228451674122500) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3784427442991343689613 : Int) * 1017195691380669649 * (750732663675000000000 : Int) = (3784427442991343689613 : Int) * 2542989228451674122500 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P05U / q11EdgeS003G018082Y) = N3.frac (3784427442991343689613) (750732663675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P05AtanArgument = N3.frac (3784427442991343689613) (750732663675000000000) := rfl
  have hInt10 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3784427442991343689613 : Int) * 750732663675000000000 = (3784427442991343689613 : Int) * 750732663675000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P05U / q11EdgeS003G018082Y) = q11EdgeS003G018082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P05LogK : Int := 1
def q11EdgeS003G018082P05LogDown : Rat := ((158180868459 : Rat) / 137438953472)
def q11EdgeS003G018082P05LogUp : Rat := ((1265446947673 : Rat) / 1099511627776)
def q11EdgeS003G018082P05LogY : Rat := ((20741914987 : Rat) / 295619821931)
theorem q11EdgeS003G018082P05LogK_exact : logRed q11EdgeS003G018082P05LogArgument = q11EdgeS003G018082P05LogK := by
  have hBridge1 : q11EdgeS003G018082P05LogArgument = N3.frac (14885490603574560556338322430827516084089769) (6466794216021240840371714372936145006250000) := rfl
  have hInt2 : (6466794216021240840371714372936145006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1344392406054893834826521913302818100814329 : Int) * 14885490603574560556338322430827516084089769 + (-3094568940862271916824609997381439516107142 : Int) * 6466794216021240840371714372936145006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P05LogArgument.num = (14885490603574560556338322430827516084089769 : Int) ∧ q11EdgeS003G018082P05LogArgument.den = (6466794216021240840371714372936145006250000 : Nat) := N3.canonical hInt2 (1344392406054893834826521913302818100814329) (-3094568940862271916824609997381439516107142) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14885490603574560556338322430827516084089769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14885490603574560556338322430827516084089769 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14885490603574560556338322430827516084089769 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6466794216021240840371714372936145006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6466794216021240840371714372936145006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6466794216021240840371714372936145006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12933588432042481680743428745872290012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14885490603574560556338322430827516084089769 : Int) * 1 * (12933588432042481680743428745872290012500000 : Int) = (14885490603574560556338322430827516084089769 : Int) * 6466794216021240840371714372936145006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P05LogArgument / pow2z (1 : Int)) = N3.frac (14885490603574560556338322430827516084089769) (12933588432042481680743428745872290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12933588432042481680743428745872290012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12933588432042481680743428745872290012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14885490603574560556338322430827516084089769 : Int) * 3 ≤ (4 : Int) * 12933588432042481680743428745872290012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7077881917446245053958747691006611797730693 rfl
  have hBridge42 : (q11EdgeS003G018082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12933588432042481680743428745872290012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12933588432042481680743428745872290012499999 rfl
  have hInt45 : (2 : Int) * 12933588432042481680743428745872290012500000 ≤ (14885490603574560556338322430827516084089769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18789294946638718307528109800737968227269307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14885490603574560556338322430827516084089769 : Int) - (Nat.log2 6466794216021240840371714372936145006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G018082P05LogDown_exact : rdn (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK) = q11EdgeS003G018082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogArgument = N3.frac (14885490603574560556338322430827516084089769) (6466794216021240840371714372936145006250000) := rfl
  have hInt10 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12933588432042481680743428745872290012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14885490603574560556338322430827516084089769 : Int) * 1 * (12933588432042481680743428745872290012500000 : Int) = (14885490603574560556338322430827516084089769 : Int) * 6466794216021240840371714372936145006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK) = N3.frac (14885490603574560556338322430827516084089769) (12933588432042481680743428745872290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12933588432042481680743428745872290012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1265446947672 : Int) * 12933588432042481680743428745872290012500000 ≤ (14885490603574560556338322430827516084089769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6570957950684763852583006865467482597823744 rfl
  have hInt18 : (14885490603574560556338322430827516084089769 : Int) * 1099511627776 < ((1265446947672 : Int)+1) * 12933588432042481680743428745872290012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6362630481357717828160421880404807414676255 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK)) = N3.frac (1265446947672) 1099511627776 := root129_rdn_cert (1265446947672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P05LogDown = N3.frac (158180868459) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265446947672 : Int) * 137438953472 = (158180868459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK)) = q11EdgeS003G018082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P05LogUp_exact : rup (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK) = q11EdgeS003G018082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogArgument = N3.frac (14885490603574560556338322430827516084089769) (6466794216021240840371714372936145006250000) := rfl
  have hInt10 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12933588432042481680743428745872290012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14885490603574560556338322430827516084089769 : Int) * 1 * (12933588432042481680743428745872290012500000 : Int) = (14885490603574560556338322430827516084089769 : Int) * 6466794216021240840371714372936145006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK) = N3.frac (14885490603574560556338322430827516084089769) (12933588432042481680743428745872290012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12933588432042481680743428745872290012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1265446947673 : Int)-1) * 12933588432042481680743428745872290012500000 < (14885490603574560556338322430827516084089769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6570957950684763852583006865467482597823743 rfl
  have hInt18 : (14885490603574560556338322430827516084089769 : Int) * 1099511627776 ≤ (1265446947673 : Int) * 12933588432042481680743428745872290012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6362630481357717828160421880404807414676256 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK)) = N3.frac (1265446947673) 1099511627776 := root129_rup_cert (1265446947673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P05LogUp = N3.frac (1265446947673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265446947673 : Int) * 1099511627776 = (1265446947673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P05LogArgument / pow2z q11EdgeS003G018082P05LogK)) = q11EdgeS003G018082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P05LogY_exact : logCoordinate q11EdgeS003G018082P05LogDown = q11EdgeS003G018082P05LogY := by
  have hBridge1 : q11EdgeS003G018082P05LogDown = N3.frac (158180868459) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((158180868459 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (20741914987 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P05LogDown - (1 : Rat)) = N3.frac (20741914987) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((158180868459 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (295619821931 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P05LogDown + (1 : Rat)) = N3.frac (295619821931) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20741914987 : Int) * 137438953472 * (295619821931 : Int) = (20741914987 : Int) * 137438953472 * (295619821931 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P05LogDown - (1 : Rat)) / (q11EdgeS003G018082P05LogDown + (1 : Rat))) = N3.frac (20741914987) (295619821931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P05LogDown = ((q11EdgeS003G018082P05LogDown - (1 : Rat)) / (q11EdgeS003G018082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P05LogDown = N3.frac (20741914987) (295619821931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt23 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20741914987 : Int) * 295619821931 = (20741914987 : Int) * 295619821931 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P05LogDown = q11EdgeS003G018082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P05LogH0 : Rat := ((2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964 : Rat) / 2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495)
def q11EdgeS003G018082P05LogH1 : Rat := ((9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701 : Rat) / 28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295)
def q11EdgeS003G018082P05LogH2 : Rat := ((66308139245723097386637996185078552796804960716366392877214647857872544 : Rat) / 330374489666657464369804043627394473006505396791297176634862631553065095)
def q11EdgeS003G018082P05LogH3 : Rat := ((108427082519139410667749370938750296420258804745 : Rat) / 756082870240376172655530907343252372845762436979)
def q11EdgeS003G018082P05LogH4 : Rat := ((965173913639629051147892 : Rat) / 8651716832733098708307339)
def q11EdgeS003G018082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P05LogP1 : Rat := ((430227037327935210169 : Rat) / 87391079118516148568761)
def q11EdgeS003G018082P05LogP2 : Rat := ((185095303647972556705503780574586201008561 : Rat) / 7637200709498749218742736437810630028745075121)
def q11EdgeS003G018082P05LogP3 : Rat := ((79633004111781791431816125882866031282750596071706731303256809 : Rat) / 667423211447792857312735441671503985871728074325852882090631578895081)
def q11EdgeS003G018082P05LogP4 : Rat := ((34260271432535162858048242309664406381488130802693971928740498110610465933595290721 : Rat) / 58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641)
def q11EdgeS003G018082P05LogP5 : Rat := ((14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849 : Rat) / 5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801)
def q11EdgeS003G018082P05LogP6 : Rat := ((6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481 : Rat) / 445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561)
theorem q11EdgeS003G018082P05LogH6_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 6 0 = q11EdgeS003G018082P05LogH6 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P05LogH5_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 5 1 = q11EdgeS003G018082P05LogH5 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430227037327935210169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87391079118516148568761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH6)) = q11EdgeS003G018082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 5 0 q11EdgeS003G018082P05LogH6 q11EdgeS003G018082P05LogH5 q11EdgeS003G018082P05LogH6_exact hBridge32
theorem q11EdgeS003G018082P05LogH4_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 4 2 = q11EdgeS003G018082P05LogH4 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH4 = N3.frac (965173913639629051147892) (8651716832733098708307339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961301870303677634256371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430227037327935210169 : Int) * (1 : Int) * (961301870303677634256371 : Int) = (430227037327935210169 : Int) * 87391079118516148568761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH5) = N3.frac (430227037327935210169) (961301870303677634256371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961301870303677634256371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8651716832733098708307339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961301870303677634256371 + (430227037327935210169 : Int) * 9) * (8651716832733098708307339 : Int) = (965173913639629051147892 : Int) * 9 * 961301870303677634256371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH5)) = N3.frac (965173913639629051147892) (8651716832733098708307339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8651716832733098708307339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8651716832733098708307339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (965173913639629051147892 : Int) * 8651716832733098708307339 = (965173913639629051147892 : Int) * 8651716832733098708307339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH5)) = q11EdgeS003G018082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 4 1 q11EdgeS003G018082P05LogH5 q11EdgeS003G018082P05LogH4 q11EdgeS003G018082P05LogH5_exact hBridge32
theorem q11EdgeS003G018082P05LogH3_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 3 3 = q11EdgeS003G018082P05LogH3 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH3 = N3.frac (108427082519139410667749370938750296420258804745) (756082870240376172655530907343252372845762436979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P05LogH4 = N3.frac (965173913639629051147892) (8651716832733098708307339) := rfl
  have hInt19 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8651716832733098708307339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (756082870240376172655530907343252372845762436979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430227037327935210169 : Int) * (965173913639629051147892 : Int) * (756082870240376172655530907343252372845762436979 : Int) = (415243913371386002673527032571386013721313748 : Int) * 87391079118516148568761 * 8651716832733098708307339 := rfl
  have hBridge23 : ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH4) = N3.frac (415243913371386002673527032571386013721313748) (756082870240376172655530907343252372845762436979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (756082870240376172655530907343252372845762436979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (756082870240376172655530907343252372845762436979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 756082870240376172655530907343252372845762436979 + (415243913371386002673527032571386013721313748 : Int) * 7) * (756082870240376172655530907343252372845762436979 : Int) = (108427082519139410667749370938750296420258804745 : Int) * 7 * 756082870240376172655530907343252372845762436979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH4)) = N3.frac (108427082519139410667749370938750296420258804745) (756082870240376172655530907343252372845762436979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (756082870240376172655530907343252372845762436979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (756082870240376172655530907343252372845762436979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108427082519139410667749370938750296420258804745 : Int) * 756082870240376172655530907343252372845762436979 = (108427082519139410667749370938750296420258804745 : Int) * 756082870240376172655530907343252372845762436979 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH4)) = q11EdgeS003G018082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 3 2 q11EdgeS003G018082P05LogH4 q11EdgeS003G018082P05LogH3 q11EdgeS003G018082P05LogH4_exact hBridge32
theorem q11EdgeS003G018082P05LogH2_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 2 4 = q11EdgeS003G018082P05LogH2 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH2 = N3.frac (66308139245723097386637996185078552796804960716366392877214647857872544) (330374489666657464369804043627394473006505396791297176634862631553065095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P05LogH3 = N3.frac (108427082519139410667749370938750296420258804745) (756082870240376172655530907343252372845762436979) := rfl
  have hInt19 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (756082870240376172655530907343252372845762436979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66074897933331492873960808725478894601301079358259435326972526310613019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430227037327935210169 : Int) * (108427082519139410667749370938750296420258804745 : Int) * (66074897933331492873960808725478894601301079358259435326972526310613019 : Int) = (46648262478320902535437491919931639100776271621391510048424309451905 : Int) * 87391079118516148568761 * 756082870240376172655530907343252372845762436979 := rfl
  have hBridge23 : ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH3) = N3.frac (46648262478320902535437491919931639100776271621391510048424309451905) (66074897933331492873960808725478894601301079358259435326972526310613019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66074897933331492873960808725478894601301079358259435326972526310613019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (330374489666657464369804043627394473006505396791297176634862631553065095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66074897933331492873960808725478894601301079358259435326972526310613019 + (46648262478320902535437491919931639100776271621391510048424309451905 : Int) * 5) * (330374489666657464369804043627394473006505396791297176634862631553065095 : Int) = (66308139245723097386637996185078552796804960716366392877214647857872544 : Int) * 5 * 66074897933331492873960808725478894601301079358259435326972526310613019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH3)) = N3.frac (66308139245723097386637996185078552796804960716366392877214647857872544) (330374489666657464369804043627394473006505396791297176634862631553065095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330374489666657464369804043627394473006505396791297176634862631553065095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330374489666657464369804043627394473006505396791297176634862631553065095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66308139245723097386637996185078552796804960716366392877214647857872544 : Int) * 330374489666657464369804043627394473006505396791297176634862631553065095 = (66308139245723097386637996185078552796804960716366392877214647857872544 : Int) * 330374489666657464369804043627394473006505396791297176634862631553065095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH3)) = q11EdgeS003G018082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 2 3 q11EdgeS003G018082P05LogH3 q11EdgeS003G018082P05LogH2 q11EdgeS003G018082P05LogH3_exact hBridge32
theorem q11EdgeS003G018082P05LogH1_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 1 5 = q11EdgeS003G018082P05LogH1 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH1 = N3.frac (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701) (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P05LogH2 = N3.frac (66308139245723097386637996185078552796804960716366392877214647857872544) (330374489666657464369804043627394473006505396791297176634862631553065095) := rfl
  have hInt19 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330374489666657464369804043627394473006505396791297176634862631553065095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430227037327935210169 : Int) * (66308139245723097386637996185078552796804960716366392877214647857872544 : Int) * (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) = (28527554298415636690577229566188435313292216749098308158165364607088711885368886357854699936 : Int) * 87391079118516148568761 * 330374489666657464369804043627394473006505396791297176634862631553065095 := rfl
  have hBridge23 : ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH2) = N3.frac (28527554298415636690577229566188435313292216749098308158165364607088711885368886357854699936) (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 + (28527554298415636690577229566188435313292216749098308158165364607088711885368886357854699936 : Int) * 3) * (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) = (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701 : Int) * 3 * 28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH2)) = N3.frac (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701) (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701 : Int) * 28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 = (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701 : Int) * 28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH2)) = q11EdgeS003G018082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 1 4 q11EdgeS003G018082P05LogH2 q11EdgeS003G018082P05LogH1 q11EdgeS003G018082P05LogH2_exact hBridge32
theorem q11EdgeS003G018082P05LogH0_exact : hsum (q11EdgeS003G018082P05LogY ^ 2) 0 6 = q11EdgeS003G018082P05LogH0 := by
  have hBridge1 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt2 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge6 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge8 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P05LogH0 = N3.frac (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964) (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P05LogH1 = N3.frac (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701) (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295) := rfl
  have hInt19 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (430227037327935210169 : Int) * (9652455276031168381805044636571277039530538389981133143605949254825855208592416498826826865701 : Int) * (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) = (4152747236347286642144223177126667308501783362043504626288268824869274264783798056285097137744896768076032972513469 : Int) * 87391079118516148568761 * 28871783165198258235343402221015265812651738519696104506343351670656299490121142837406916497295 := rfl
  have hBridge23 : ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH1) = N3.frac (4152747236347286642144223177126667308501783362043504626288268824869274264783798056285097137744896768076032972513469) (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 + (4152747236347286642144223177126667308501783362043504626288268824869274264783798056285097137744896768076032972513469 : Int) * 1) * (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) = (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964 : Int) * 1 * 2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH1)) = N3.frac (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964) (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964 : Int) * 2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 = (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964 : Int) * 2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P05LogY ^ 2) * q11EdgeS003G018082P05LogH1)) = q11EdgeS003G018082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 0 5 q11EdgeS003G018082P05LogH1 q11EdgeS003G018082P05LogH0 q11EdgeS003G018082P05LogH1_exact hBridge32
theorem q11EdgeS003G018082P05LogP0_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P05LogP0 := by
  have hBridge1 : q11EdgeS003G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P05LogP1_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P05LogP1 := by
  have hBridge1 : q11EdgeS003G018082P05LogP1 = N3.frac (430227037327935210169) (87391079118516148568761) := rfl
  have hBridge2 : q11EdgeS003G018082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt4 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge8 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge10 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (430227037327935210169 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 1 * 87391079118516148568761 := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogP0 * (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430227037327935210169 : Int) * 87391079118516148568761 = (430227037327935210169 : Int) * 87391079118516148568761 := rfl
  have hBridge19 : (q11EdgeS003G018082P05LogP0 * (q11EdgeS003G018082P05LogY ^ 2)) = q11EdgeS003G018082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 0 q11EdgeS003G018082P05LogP0 q11EdgeS003G018082P05LogP1 q11EdgeS003G018082P05LogP0_exact hBridge19
theorem q11EdgeS003G018082P05LogP2_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P05LogP2 := by
  have hBridge1 : q11EdgeS003G018082P05LogP2 = N3.frac (185095303647972556705503780574586201008561) (7637200709498749218742736437810630028745075121) := rfl
  have hBridge2 : q11EdgeS003G018082P05LogP1 = N3.frac (430227037327935210169) (87391079118516148568761) := rfl
  have hBridge3 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt4 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge8 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge10 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge9.trans hBridge8
  have hInt11 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7637200709498749218742736437810630028745075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430227037327935210169 : Int) * (430227037327935210169 : Int) * (7637200709498749218742736437810630028745075121 : Int) = (185095303647972556705503780574586201008561 : Int) * 87391079118516148568761 * 87391079118516148568761 := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogP1 * (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (185095303647972556705503780574586201008561) (7637200709498749218742736437810630028745075121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7637200709498749218742736437810630028745075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7637200709498749218742736437810630028745075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185095303647972556705503780574586201008561 : Int) * 7637200709498749218742736437810630028745075121 = (185095303647972556705503780574586201008561 : Int) * 7637200709498749218742736437810630028745075121 := rfl
  have hBridge19 : (q11EdgeS003G018082P05LogP1 * (q11EdgeS003G018082P05LogY ^ 2)) = q11EdgeS003G018082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 1 q11EdgeS003G018082P05LogP1 q11EdgeS003G018082P05LogP2 q11EdgeS003G018082P05LogP1_exact hBridge19
theorem q11EdgeS003G018082P05LogP3_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P05LogP3 := by
  have hBridge1 : q11EdgeS003G018082P05LogP3 = N3.frac (79633004111781791431816125882866031282750596071706731303256809) (667423211447792857312735441671503985871728074325852882090631578895081) := rfl
  have hBridge2 : q11EdgeS003G018082P05LogP2 = N3.frac (185095303647972556705503780574586201008561) (7637200709498749218742736437810630028745075121) := rfl
  have hBridge3 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt4 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge8 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge10 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge9.trans hBridge8
  have hInt11 : (7637200709498749218742736437810630028745075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (667423211447792857312735441671503985871728074325852882090631578895081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185095303647972556705503780574586201008561 : Int) * (430227037327935210169 : Int) * (667423211447792857312735441671503985871728074325852882090631578895081 : Int) = (79633004111781791431816125882866031282750596071706731303256809 : Int) * 7637200709498749218742736437810630028745075121 * 87391079118516148568761 := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogP2 * (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (79633004111781791431816125882866031282750596071706731303256809) (667423211447792857312735441671503985871728074325852882090631578895081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667423211447792857312735441671503985871728074325852882090631578895081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (667423211447792857312735441671503985871728074325852882090631578895081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79633004111781791431816125882866031282750596071706731303256809 : Int) * 667423211447792857312735441671503985871728074325852882090631578895081 = (79633004111781791431816125882866031282750596071706731303256809 : Int) * 667423211447792857312735441671503985871728074325852882090631578895081 := rfl
  have hBridge19 : (q11EdgeS003G018082P05LogP2 * (q11EdgeS003G018082P05LogY ^ 2)) = q11EdgeS003G018082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 2 q11EdgeS003G018082P05LogP2 q11EdgeS003G018082P05LogP3 q11EdgeS003G018082P05LogP2_exact hBridge19
theorem q11EdgeS003G018082P05LogP4_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P05LogP4 := by
  have hBridge1 : q11EdgeS003G018082P05LogP4 = N3.frac (34260271432535162858048242309664406381488130802693971928740498110610465933595290721) (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641) := rfl
  have hBridge2 : q11EdgeS003G018082P05LogP3 = N3.frac (79633004111781791431816125882866031282750596071706731303256809) (667423211447792857312735441671503985871728074325852882090631578895081) := rfl
  have hBridge3 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt4 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge8 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge10 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge9.trans hBridge8
  have hInt11 : (667423211447792857312735441671503985871728074325852882090631578895081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79633004111781791431816125882866031282750596071706731303256809 : Int) * (430227037327935210169 : Int) * (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 : Int) = (34260271432535162858048242309664406381488130802693971928740498110610465933595290721 : Int) * 667423211447792857312735441671503985871728074325852882090631578895081 * 87391079118516148568761 := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogP3 * (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (34260271432535162858048242309664406381488130802693971928740498110610465933595290721) (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34260271432535162858048242309664406381488130802693971928740498110610465933595290721 : Int) * 58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 = (34260271432535162858048242309664406381488130802693971928740498110610465933595290721 : Int) * 58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 := rfl
  have hBridge19 : (q11EdgeS003G018082P05LogP3 * (q11EdgeS003G018082P05LogY ^ 2)) = q11EdgeS003G018082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 3 q11EdgeS003G018082P05LogP3 q11EdgeS003G018082P05LogP4 q11EdgeS003G018082P05LogP3_exact hBridge19
theorem q11EdgeS003G018082P05LogP5_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P05LogP5 := by
  have hBridge1 : q11EdgeS003G018082P05LogP5 = N3.frac (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849) (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801) := rfl
  have hBridge2 : q11EdgeS003G018082P05LogP4 = N3.frac (34260271432535162858048242309664406381488130802693971928740498110610465933595290721) (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641) := rfl
  have hBridge3 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt4 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge8 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge10 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge9.trans hBridge8
  have hInt11 : (58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34260271432535162858048242309664406381488130802693971928740498110610465933595290721 : Int) * (430227037327935210169 : Int) * (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 : Int) = (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849 : Int) * 58326834677168198455239196406091446086165128322618392942107781152841009070951803711933164641 * 87391079118516148568761 := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogP4 * (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849) (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849 : Int) * 5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 = (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849 : Int) * 5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 := rfl
  have hBridge19 : (q11EdgeS003G018082P05LogP4 * (q11EdgeS003G018082P05LogY ^ 2)) = q11EdgeS003G018082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 4 q11EdgeS003G018082P05LogP4 q11EdgeS003G018082P05LogP5 q11EdgeS003G018082P05LogP4_exact hBridge19
theorem q11EdgeS003G018082P05LogP6_exact : (q11EdgeS003G018082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P05LogP6 := by
  have hBridge1 : q11EdgeS003G018082P05LogP6 = N3.frac (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481) (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561) := rfl
  have hBridge2 : q11EdgeS003G018082P05LogP5 = N3.frac (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849) (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801) := rfl
  have hBridge3 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hInt4 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge8 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge10 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge9.trans hBridge8
  have hInt11 : (5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14739695076470497827405952228281647076832365252483394126423609999872940559164931238874010137379790541849 : Int) * (430227037327935210169 : Int) * (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 : Int) = (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481 : Int) * 5097245024005017331634313823856615344406000049294025532592581284592400709367145051175316063655676776703941522379801 * 87391079118516148568761 := rfl
  have hBridge15 : (q11EdgeS003G018082P05LogP5 * (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481) (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481 : Int) * 445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 = (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481 : Int) * 445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 := rfl
  have hBridge19 : (q11EdgeS003G018082P05LogP5 * (q11EdgeS003G018082P05LogY ^ 2)) = q11EdgeS003G018082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05LogY ^ 2) 5 q11EdgeS003G018082P05LogP5 q11EdgeS003G018082P05LogP6 q11EdgeS003G018082P05LogP5_exact hBridge19
def q11EdgeS003G018082P05LogPositive : QI := ⟨((458334969165 : Rat) / 549755813888), ((916669938331 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P05LogPositive_exact : logPos q11EdgeS003G018082P05LogArgument q11EdgeS003G018082P05LogK = q11EdgeS003G018082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P05LogArgument q11EdgeS003G018082P05LogK q11EdgeS003G018082P05LogDown q11EdgeS003G018082P05LogUp q11EdgeS003G018082P05LogY q11EdgeS003G018082P05LogH0 q11EdgeS003G018082P05LogP6 q11EdgeS003G018082P05LogPositive
    q11EdgeS003G018082P05LogDown_exact q11EdgeS003G018082P05LogUp_exact q11EdgeS003G018082P05LogY_exact q11EdgeS003G018082P05LogH0_exact q11EdgeS003G018082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P05LogDown = N3.frac (158180868459) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G018082P05LogUp = N3.frac (1265446947673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P05LogY = N3.frac (20741914987) (295619821931) := rfl
  have hBridge7 : q11EdgeS003G018082P05LogH0 = N3.frac (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964) (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495) := rfl
  have hBridge8 : q11EdgeS003G018082P05LogP6 = N3.frac (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481) (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (158180868459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158180868458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (295619821931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295619821930 rfl
  have hInt15 : (0 : Int) * 295619821931 ≤ (20741914987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20741914987 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G018082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20741914987 : Int) * (2527289034118830865801129565986151262789471807762586143259616004698107625401520598388066548647304901236527086550514964 : Int) * (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) = (52420814293270132274278635106256956312101920715244768462755158239712740965854781992294645587340898108116476008353572464359365468 : Int) * 295619821931 * 2523136286882483579158985342809024595480970024400542638633327735873238351136736800331781451509560004468451053578001495 := rfl
  have hBridge21 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0) = N3.frac (52420814293270132274278635106256956312101920715244768462755158239712740965854781992294645587340898108116476008353572464359365468) (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (52420814293270132274278635106256956312101920715244768462755158239712740965854781992294645587340898108116476008353572464359365468 : Int) * (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) = (104841628586540264548557270212513912624203841430489536925510316479425481931709563984589291174681796216232952016707144928718730936 : Int) * 1 * 745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) = N3.frac (104841628586540264548557270212513912624203841430489536925510316479425481931709563984589291174681796216232952016707144928718730936) (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (131684956237157700942467769510134630024245616521364764435855518680588686668038090701167988897387335726772320502235127592051554100407608422055818379291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20741914987 : Int) * (6341415343867055700929127455095589455408415648144193736568947739120092294878674386775300702667452285813797945727450204862481 : Int) * (131684956237157700942467769510134630024245616521364764435855518680588686668038090701167988897387335726772320502235127592051554100407608422055818379291 : Int) = (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * 295619821931 * 445453743179285214581579882408100637819897478089062953376654365428776416361632419324441058051830396989917062782547122039899291736805996561 := rfl
  have hBridge31 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) = N3.frac (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747) (131684956237157700942467769510134630024245616521364764435855518680588686668038090701167988897387335726772320502235127592051554100407608422055818379291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (295619821931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (20741914987 : Int) * (20741914987 : Int) * (87391079118516148568761 : Int) = (430227037327935210169 : Int) * 295619821931 * 295619821931 := rfl
  have hBridge36 : (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) = N3.frac (430227037327935210169) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G018082P05LogY ^ 2) = (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogY) := pow_two q11EdgeS003G018082P05LogY
  have hBridge38 : (q11EdgeS003G018082P05LogY ^ 2) = N3.frac (430227037327935210169) (87391079118516148568761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87391079118516148568761 - (430227037327935210169 : Int) * 1) * (87391079118516148568761 : Int) = (86960852081188213358592 : Int) * 1 * 87391079118516148568761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2)) = N3.frac (86960852081188213358592) (87391079118516148568761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (131684956237157700942467769510134630024245616521364764435855518680588686668038090701167988897387335726772320502235127592051554100407608422055818379291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87391079118516148568761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (131036670060192901367059121420963373630980336389814907352652832686588027120662590059272372235671511917255997504837017842137535820477474524272894410752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86960852081188213358592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * 87391079118516148568761 * (131036670060192901367059121420963373630980336389814907352652832686588027120662590059272372235671511917255997504837017842137535820477474524272894410752 : Int) = (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * 131684956237157700942467769510134630024245616521364764435855518680588686668038090701167988897387335726772320502235127592051554100407608422055818379291 * (86960852081188213358592 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))) = N3.frac (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747) (131036670060192901367059121420963373630980336389814907352652832686588027120662590059272372235671511917255997504837017842137535820477474524272894410752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (131036670060192901367059121420963373630980336389814907352652832686588027120662590059272372235671511917255997504837017842137535820477474524272894410752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * (65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 : Int) = (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * 1 * 131036670060192901367059121420963373630980336389814907352652832686588027120662590059272372235671511917255997504837017842137535820477474524272894410752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2)))) = N3.frac (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747) (65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G018082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G018082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G018082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1265446947673 : Int) * 137438953472 - (158180868459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G018082P05LogUp - q11EdgeS003G018082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265446947672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (158180868459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1265446947672 : Int) = (1 : Int) * 1099511627776 * (158180868459 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G018082P05LogUp - q11EdgeS003G018082P05LogDown) / q11EdgeS003G018082P05LogDown) = N3.frac (1) (1265446947672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (400389825183922754177125093230721419427995472302212216910883655431241193979802358514443359608996286413837770153668665628753581673681172157500510699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((104841628586540264548557270212513912624203841430489536925510316479425481931709563984589291174681796216232952016707144928718730936 : Int) * 65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 - (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * 745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845) * (400389825183922754177125093230721419427995472302212216910883655431241193979802358514443359608996286413837770153668665628753581673681172157500510699520 : Int) = (56278502194227601421155831157166216459016700571226111047581851818303626896521437446156489227607137255908142521127971641201205098463893905055468568411 : Int) * 745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 * 65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) = N3.frac (56278502194227601421155831157166216459016700571226111047581851818303626896521437446156489227607137255908142521127971641201205098463893905055468568411) (400389825183922754177125093230721419427995472302212216910883655431241193979802358514443359608996286413837770153668665628753581673681172157500510699520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G018082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (400389825183922754177125093230721419427995472302212216910883655431241193979802358514443359608996286413837770153668665628753581673681172157500510699520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (38184149282829547326767453501770154898452326994153234187210431616901511571865306712574325524234417573341156974188677370906217734687916961431552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((56278502194227601421155831157166216459016700571226111047581851818303626896521437446156489227607137255908142521127971641201205098463893905055468568411 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 400389825183922754177125093230721419427995472302212216910883655431241193979802358514443359608996286413837770153668665628753581673681172157500510699520) * (38184149282829547326767453501770154898452326994153234187210431616901511571865306712574325524234417573341156974188677370906217734687916961431552000000000000000000000 : Int) = (31834371628318123280228946262246608472225213300896737752079624368698350215796354497830280542105213858977559243529502620246124817244111609214577491520117213685822059 : Int) * 400389825183922754177125093230721419427995472302212216910883655431241193979802358514443359608996286413837770153668665628753581673681172157500510699520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogK : Rat) * L2.lo)) = N3.frac (31834371628318123280228946262246608472225213300896737752079624368698350215796354497830280542105213858977559243529502620246124817244111609214577491520117213685822059) (38184149282829547326767453501770154898452326994153234187210431616901511571865306712574325524234417573341156974188677370906217734687916961431552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3603508426655304787594125839076492774851959250719909952197952898881170745818221226629990236480966577724539931383017990658782235063130549417504596295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((104841628586540264548557270212513912624203841430489536925510316479425481931709563984589291174681796216232952016707144928718730936 : Int) * 65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 + (131533097959747841178665658585680376442734984738167370801570987068874808563967199609747644246089659444228623101874012021533314927902747 : Int) * 745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845) * (3603508426655304787594125839076492774851959250719909952197952898881170745818221226629990236480966577724539931383017990658782235063130549417504596295680 : Int) = (506506519748062881431178052677025601353594729982443700276557864775520814877270513244350439440421307544040352552690609919352052027497413810141286417869 : Int) * 745889099835844326794010789779842842255883665912437139852557226480810122151362184346495934415264839665123064766118142370751786845 * 65518335030096450683529560710481686815490168194907453676326416343294013560331295029636186117835755958627998752418508921068767910238737262136447205376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) = N3.frac (506506519748062881431178052677025601353594729982443700276557864775520814877270513244350439440421307544040352552690609919352052027497413810141286417869) (3603508426655304787594125839076492774851959250719909952197952898881170745818221226629990236480966577724539931383017990658782235063130549417504596295680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3603508426655304787594125839076492774851959250719909952197952898881170745818221226629990236480966577724539931383017990658782235063130549417504596295680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265446947672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1201169475551768262531375279692164258283986416906636650732650966293723581939407075543330078826988859241513310461005996886260745021043516472501532098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((506506519748062881431178052677025601353594729982443700276557864775520814877270513244350439440421307544040352552690609919352052027497413810141286417869 : Int) * 1265446947672 + (1 : Int) * 3603508426655304787594125839076492774851959250719909952197952898881170745818221226629990236480966577724539931383017990658782235063130549417504596295680) * (1201169475551768262531375279692164258283986416906636650732650966293723581939407075543330078826988859241513310461005996886260745021043516472501532098560 : Int) = (168835506583636832859352041367046285746242852526743072598459883077861756529372702828480032626398013083720272590019947648668689138159775220101269701103 : Int) * 3603508426655304787594125839076492774851959250719909952197952898881170745818221226629990236480966577724539931383017990658782235063130549417504596295680 * 1265446947672 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogUp - q11EdgeS003G018082P05LogDown) / q11EdgeS003G018082P05LogDown)) = N3.frac (168835506583636832859352041367046285746242852526743072598459883077861756529372702828480032626398013083720272590019947648668689138159775220101269701103) (1201169475551768262531375279692164258283986416906636650732650966293723581939407075543330078826988859241513310461005996886260745021043516472501532098560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G018082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1201169475551768262531375279692164258283986416906636650732650966293723581939407075543330078826988859241513310461005996886260745021043516472501532098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (114552447848488641980302360505310464695356980982459702561631294850704534715595920137722976572703252720023470922566032112718653204063750884294656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((168835506583636832859352041367046285746242852526743072598459883077861756529372702828480032626398013083720272590019947648668689138159775220101269701103 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1201169475551768262531375279692164258283986416906636650732650966293723581939407075543330078826988859241513310461005996886260745021043516472501532098560) * (114552447848488641980302360505310464695356980982459702561631294850704534715595920137722976572703252720023470922566032112718653204063750884294656000000000000000000000 : Int) = (95503114885045353097702612309221686972893227001074775149129642496187663151446093356495935060221816083266903872085454346668491787359804796613184830983829149265979583 : Int) * 1201169475551768262531375279692164258283986416906636650732650966293723581939407075543330078826988859241513310461005996886260745021043516472501532098560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogUp - q11EdgeS003G018082P05LogDown) / q11EdgeS003G018082P05LogDown)) + ((q11EdgeS003G018082P05LogK : Rat) * L2.hi)) = N3.frac (95503114885045353097702612309221686972893227001074775149129642496187663151446093356495935060221816083266903872085454346668491787359804796613184830983829149265979583) (114552447848488641980302360505310464695356980982459702561631294850704534715595920137722976572703252720023470922566032112718653204063750884294656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38184149282829547326767453501770154898452326994153234187210431616901511571865306712574325524234417573341156974188677370906217734687916961431552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (916669938330 : Int) * 38184149282829547326767453501770154898452326994153234187210431616901511571865306712574325524234417573341156974188677370906217734687916961431552000000000000000000000 ≤ (31834371628318123280228946262246608472225213300896737752079624368698350215796354497830280542105213858977559243529502620246124817244111609214577491520117213685822059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3296509076231343037209019432854763162338753317024893792368629830418534754068805191534918522904059328214334093604724494218526966917138213186754270015836743777910784 rfl
  have hInt114 : (31834371628318123280228946262246608472225213300896737752079624368698350215796354497830280542105213858977559243529502620246124817244111609214577491520117213685822059 : Int) * 1099511627776 < ((916669938330 : Int)+1) * 38184149282829547326767453501770154898452326994153234187210431616901511571865306712574325524234417573341156974188677370906217734687916961431552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34887640206598204289558434068915391736113573677128340394841801786482976817796501521039407001330358245126822880583952876687690767770778748244797729984163256222089215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogK : Rat) * L2.lo))) = N3.frac (916669938330) 1099511627776 := root129_rdn_cert (916669938330 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (114552447848488641980302360505310464695356980982459702561631294850704534715595920137722976572703252720023470922566032112718653204063750884294656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((916669938331 : Int)-1) * 114552447848488641980302360505310464695356980982459702561631294850704534715595920137722976572703252720023470922566032112718653204063750884294656000000000000000000000 < (95503114885045353097702612309221686972893227001074775149129642496187663151446093356495935060221816083266903872085454346668491787359804796613184830983829149265979583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109926676250469346923419989410040013670882566832024295642868991219411912870778980067752157085370385523242334359400566561091204822910184270016947442914486883511697407 rfl
  have hInt118 : (95503114885045353097702612309221686972893227001074775149129642496187663151446093356495935060221816083266903872085454346668491787359804796613184830983829149265979583 : Int) * 1099511627776 ≤ (916669938331 : Int) * 114552447848488641980302360505310464695356980982459702561631294850704534715595920137722976572703252720023470922566032112718653204063750884294656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4625771598019295056882371095270451024474414150435406918762303631292621844816940069970819487332867196781136563165465551627448381153566614277708557085513116488302592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogUp - q11EdgeS003G018082P05LogDown) / q11EdgeS003G018082P05LogDown)) + ((q11EdgeS003G018082P05LogK : Rat) * L2.hi))) = N3.frac (916669938331) 1099511627776 := root129_rup_cert (916669938331 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G018082P05LogPositive.lo = N3.frac (458334969165) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G018082P05LogPositive.hi = N3.frac (916669938331) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (916669938330 : Int) * 549755813888 = (458334969165 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogK : Rat) * L2.lo))) = q11EdgeS003G018082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (916669938331 : Int) * 1099511627776 = (916669938331 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P05LogY * q11EdgeS003G018082P05LogP6) / ((1 : Rat) - (q11EdgeS003G018082P05LogY ^ 2))))) + ((q11EdgeS003G018082P05LogUp - q11EdgeS003G018082P05LogDown) / q11EdgeS003G018082P05LogDown)) + ((q11EdgeS003G018082P05LogK : Rat) * L2.hi))) = q11EdgeS003G018082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G018082P05LogValue : QI := ⟨((458334969165 : Rat) / 549755813888), ((916669938331 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P05LogValue_exact : logI q11EdgeS003G018082P05LogArgument = q11EdgeS003G018082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P05LogArgument q11EdgeS003G018082P05LogK q11EdgeS003G018082P05LogPositive q11EdgeS003G018082P05LogValue q11EdgeS003G018082P05LogK_exact q11EdgeS003G018082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P05LogArgument = N3.frac (14885490603574560556338322430827516084089769) (6466794216021240840371714372936145006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6466794216021240840371714372936145006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6466794216021240840371714372936145006249999 rfl
  have hInt7 : (0 : Int) * 6466794216021240840371714372936145006250000 < (14885490603574560556338322430827516084089769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14885490603574560556338322430827516084089768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P05LogPositive.lo = N3.frac (458334969165) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G018082P05LogPositive.hi = N3.frac (916669938331) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082P05LogValue.lo = N3.frac (458334969165) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G018082P05LogValue.hi = N3.frac (916669938331) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (458334969165 : Int) * 549755813888 = (458334969165 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G018082P05LogPositive.lo = q11EdgeS003G018082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (916669938331 : Int) * 1099511627776 = (916669938331 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082P05LogPositive.hi = q11EdgeS003G018082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P05AtanMagnitude : Rat := ((3784427442991343689613 : Rat) / 750732663675000000000)
def q11EdgeS003G018082P05AtanReduced : Rat := ((750732663675000000000 : Rat) / 3784427442991343689613)
def q11EdgeS003G018082P05AtanRatio : Rat := ((-781496788291343689613 : Rat) / 15888442435640374758452)
def q11EdgeS003G018082P05AtanDown : Rat := ((-54081122759 : Rat) / 1099511627776)
def q11EdgeS003G018082P05AtanUp : Rat := ((-27040561379 : Rat) / 549755813888)
def q11EdgeS003G018082P05AtanIndex : Nat := 1
theorem q11EdgeS003G018082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P05AtanArgument = q11EdgeS003G018082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P05AtanArgument = N3.frac (3784427442991343689613) (750732663675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt5 : (0 : Int) * 750732663675000000000 ≤ (3784427442991343689613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3784427442991343689613 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P05AtanMagnitude = N3.frac (3784427442991343689613) (750732663675000000000) := rfl
  have hInt8 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3784427442991343689613 : Int) * 750732663675000000000 = (3784427442991343689613 : Int) * 750732663675000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P05AtanArgument = q11EdgeS003G018082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P05AtanMagnitude = q11EdgeS003G018082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P05AtanMagnitude = N3.frac (3784427442991343689613) (750732663675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt5 : (1 : Int) * 750732663675000000000 < (3784427442991343689613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3033694779316343689612 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 750732663675000000000 * (3784427442991343689613 : Int) = (750732663675000000000 : Int) * 1 * (3784427442991343689613 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P05AtanMagnitude) = N3.frac (750732663675000000000) (3784427442991343689613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P05AtanReduced = N3.frac (750732663675000000000) (3784427442991343689613) := rfl
  have hInt14 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (750732663675000000000 : Int) * 3784427442991343689613 = (750732663675000000000 : Int) * 3784427442991343689613 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P05AtanMagnitude) = q11EdgeS003G018082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P05AtanIndex_exact : atIdx q11EdgeS003G018082P05AtanReduced = q11EdgeS003G018082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P05AtanReduced = N3.frac (750732663675000000000) (3784427442991343689613) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3784427442991343689613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3784427442991343689612 rfl
  have hInt12 : (1 : Int) * 3784427442991343689613 ≤ (750732663675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2221433866408656310387 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3784427442991343689613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3784427442991343689612 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (750732663675000000000 : Int) * 8 < (3 : Int) * 3784427442991343689613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5347421019574031068838 rfl
  have hBridge25 : q11EdgeS003G018082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P05AtanIndex]
theorem q11EdgeS003G018082P05AtanRatio_exact : (q11EdgeS003G018082P05AtanReduced - (q11EdgeS003G018082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P05AtanReduced * ((q11EdgeS003G018082P05AtanIndex : Rat) / 4)) = q11EdgeS003G018082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P05AtanReduced = N3.frac (750732663675000000000) (3784427442991343689613) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15137709771965374758452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((750732663675000000000 : Int) * 4 - (1 : Int) * 3784427442991343689613) * (15137709771965374758452 : Int) = (-781496788291343689613 : Int) * 3784427442991343689613 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P05AtanReduced - ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-781496788291343689613) (15137709771965374758452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (750732663675000000000 : Int) * (1 : Int) * (3784427442991343689613 : Int) = (187683165918750000000 : Int) * 3784427442991343689613 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P05AtanReduced * ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (187683165918750000000) (3784427442991343689613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3784427442991343689613 + (187683165918750000000 : Int) * 1) * (3784427442991343689613 : Int) = (3972110608910093689613 : Int) * 1 * 3784427442991343689613 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P05AtanReduced * ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3972110608910093689613) (3784427442991343689613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15137709771965374758452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3784427442991343689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15888442435640374758452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3972110608910093689613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-781496788291343689613 : Int) * 3784427442991343689613 * (15888442435640374758452 : Int) = (-781496788291343689613 : Int) * 15137709771965374758452 * (3972110608910093689613 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P05AtanReduced - ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P05AtanReduced * ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-781496788291343689613) (15888442435640374758452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P05AtanRatio = N3.frac (-781496788291343689613) (15888442435640374758452) := rfl
  have hInt35 : (15888442435640374758452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15888442435640374758452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-781496788291343689613 : Int) * 15888442435640374758452 = (-781496788291343689613 : Int) * 15888442435640374758452 := rfl
  have hBridge38 : ((q11EdgeS003G018082P05AtanReduced - ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P05AtanReduced * ((q11EdgeS003G018082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P05AtanDown_exact : rdn q11EdgeS003G018082P05AtanRatio = q11EdgeS003G018082P05AtanDown := by
  have hBridge1 : q11EdgeS003G018082P05AtanRatio = N3.frac (-781496788291343689613) (15888442435640374758452) := rfl
  have hInt2 : 0 < (15888442435640374758452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54081122759 : Int) * 15888442435640374758452 ≤ (-781496788291343689613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15240706191952251318380 rfl
  have hInt4 : (-781496788291343689613 : Int) * 1099511627776 < ((-54081122759 : Int)+1) * 15888442435640374758452 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647736243688123440071 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P05AtanRatio) = N3.frac (-54081122759) 1099511627776 := root129_rdn_cert (-54081122759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54081122759 : Int) * 1099511627776 = (-54081122759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P05AtanRatio) = q11EdgeS003G018082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P05AtanUp_exact : rup q11EdgeS003G018082P05AtanRatio = q11EdgeS003G018082P05AtanUp := by
  have hBridge1 : q11EdgeS003G018082P05AtanRatio = N3.frac (-781496788291343689613) (15888442435640374758452) := rfl
  have hInt2 : 0 < (15888442435640374758452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54081122758 : Int)-1) * 15888442435640374758452 < (-781496788291343689613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15240706191952251318379 rfl
  have hInt4 : (-781496788291343689613 : Int) * 1099511627776 ≤ (-54081122758 : Int) * 15888442435640374758452 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 647736243688123440072 rfl
  have hBridge5 : (rup q11EdgeS003G018082P05AtanRatio) = N3.frac (-54081122758) 1099511627776 := root129_rup_cert (-54081122758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P05AtanUp = N3.frac (-27040561379) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54081122758 : Int) * 549755813888 = (-27040561379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P05AtanRatio) = q11EdgeS003G018082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P05AtanH0 : Rat := ((8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G018082P05AtanH1 : Rat := ((2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G018082P05AtanH2 : Rat := ((1222313085750164031350069799898394600803746137980307084071186601905948521493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G018082P05AtanH3 : Rat := ((144416942308101718087469330532643450687171282636255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082P05AtanH4 : Rat := ((13271861105211054671819207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P05AtanP1 : Rat := ((2924767838874027772081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082P05AtanP2 : Rat := ((8554266911311850879366530808124876483070561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082P05AtanP3 : Rat := ((25019244747349166690503361362345017440230762583148591144748807441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082P05AtanP4 : Rat := ((73175482389964793238159985236571120260708094260342783154241934224710648108038904854721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082P05AtanP5 : Rat := ((214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082P05AtanP6 : Rat := ((625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082P05AtanH6_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 6 0 = q11EdgeS003G018082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P05AtanH5_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 5 1 = q11EdgeS003G018082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2924767838874027772081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH6)) = q11EdgeS003G018082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P05AtanDown ^ 2) 5 0 q11EdgeS003G018082P05AtanH6 q11EdgeS003G018082P05AtanH5 q11EdgeS003G018082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0db873617a6a7903 : q11EdgeS003G018082P05AtanH4 = N3.frac (13271861105211054671819207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanH4_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 4 2 = q11EdgeS003G018082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH4 = N3.frac (13271861105211054671819207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0db873617a6a7903
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2924767838874027772081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2924767838874027772081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH5) = N3.frac (-2924767838874027772081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2924767838874027772081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271861105211054671819207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH5)) = N3.frac (13271861105211054671819207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271861105211054671819207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271861105211054671819207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH5)) = q11EdgeS003G018082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P05AtanDown ^ 2) 4 1 q11EdgeS003G018082P05AtanH5 q11EdgeS003G018082P05AtanH4 q11EdgeS003G018082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_84fd7ca7b6144582 : q11EdgeS003G018082P05AtanH3 = N3.frac (144416942308101718087469330532643450687171282636255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanH3_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 3 3 = q11EdgeS003G018082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH3 = N3.frac (144416942308101718087469330532643450687171282636255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84fd7ca7b6144582
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P05AtanH4 = N3.frac (13271861105211054671819207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0db873617a6a7903
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2924767838874027772081 : Int) * (13271861105211054671819207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-38817112522524402099352558038366894109434159767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH4) = N3.frac (-38817112522524402099352558038366894109434159767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-38817112522524402099352558038366894109434159767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144416942308101718087469330532643450687171282636255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH4)) = N3.frac (144416942308101718087469330532643450687171282636255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144416942308101718087469330532643450687171282636255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144416942308101718087469330532643450687171282636255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH4)) = q11EdgeS003G018082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P05AtanDown ^ 2) 3 2 q11EdgeS003G018082P05AtanH4 q11EdgeS003G018082P05AtanH3 q11EdgeS003G018082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e7a5794295ac516 : q11EdgeS003G018082P05AtanH2 = N3.frac (1222313085750164031350069799898394600803746137980307084071186601905948521493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanH2_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 2 4 = q11EdgeS003G018082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH2 = N3.frac (1222313085750164031350069799898394600803746137980307084071186601905948521493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e7a5794295ac516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P05AtanH3 = N3.frac (144416942308101718087469330532643450687171282636255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_84fd7ca7b6144582
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2924767838874027772081 : Int) * (144416942308101718087469330532643450687171282636255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-422386028251261810231073623289586132940040510899370781417299117967396655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH3) = N3.frac (-422386028251261810231073623289586132940040510899370781417299117967396655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-422386028251261810231073623289586132940040510899370781417299117967396655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222313085750164031350069799898394600803746137980307084071186601905948521493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH3)) = N3.frac (1222313085750164031350069799898394600803746137980307084071186601905948521493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222313085750164031350069799898394600803746137980307084071186601905948521493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222313085750164031350069799898394600803746137980307084071186601905948521493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH3)) = q11EdgeS003G018082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P05AtanDown ^ 2) 2 3 q11EdgeS003G018082P05AtanH3 q11EdgeS003G018082P05AtanH2 q11EdgeS003G018082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1a9e97101f49e41c : q11EdgeS003G018082P05AtanH1 = N3.frac (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanH1_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 1 5 = q11EdgeS003G018082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH1 = N3.frac (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a9e97101f49e41c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P05AtanH2 = N3.frac (1222313085750164031350069799898394600803746137980307084071186601905948521493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e7a5794295ac516
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2924767838874027772081 : Int) * (1222313085750164031350069799898394600803746137980307084071186601905948521493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3574982002236951445240776046699123142052680967390610045752604493493988525416251396675602733836933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH2) = N3.frac (-3574982002236951445240776046699123142052680967390610045752604493493988525416251396675602733836933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3574982002236951445240776046699123142052680967390610045752604493493988525416251396675602733836933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH2)) = N3.frac (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH2)) = q11EdgeS003G018082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P05AtanDown ^ 2) 1 4 q11EdgeS003G018082P05AtanH2 q11EdgeS003G018082P05AtanH1 q11EdgeS003G018082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8972a32badddb78e : q11EdgeS003G018082P05AtanH0 = N3.frac (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanH0_exact : hsum (-q11EdgeS003G018082P05AtanDown ^ 2) 0 6 = q11EdgeS003G018082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge8 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (-2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P05AtanH0 = N3.frac (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8972a32badddb78e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P05AtanH1 = N3.frac (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a9e97101f49e41c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2924767838874027772081 : Int) * (2463490044486414193721009294579133569224071042354543339243080452541169794751223583879845607677908347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7205136453500212176868093705294667302196403144165936552821293874945686571415439839914811686409117878894319606370523460107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH1) = N3.frac (-7205136453500212176868093705294667302196403144165936552821293874945686571415439839914811686409117878894319606370523460107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7205136453500212176868093705294667302196403144165936552821293874945686571415439839914811686409117878894319606370523460107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH1)) = N3.frac (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P05AtanDown ^ 2)) * q11EdgeS003G018082P05AtanH1)) = q11EdgeS003G018082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P05AtanDown ^ 2) 0 5 q11EdgeS003G018082P05AtanH1 q11EdgeS003G018082P05AtanH0 q11EdgeS003G018082P05AtanH1_exact hBridge33
theorem q11EdgeS003G018082P05AtanP0_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58ea6ecfa433f120 : q11EdgeS003G018082P05AtanP1 = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanP1_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP1 = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ea6ecfa433f120
  have hBridge2 : q11EdgeS003G018082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge10 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2924767838874027772081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05AtanP0 * (q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2924767838874027772081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2924767838874027772081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P05AtanP0 * (q11EdgeS003G018082P05AtanDown ^ 2)) = q11EdgeS003G018082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05AtanDown ^ 2) 0 q11EdgeS003G018082P05AtanP0 q11EdgeS003G018082P05AtanP1 q11EdgeS003G018082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1258423d50102da5 : q11EdgeS003G018082P05AtanP2 = N3.frac (8554266911311850879366530808124876483070561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanP2_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP2 = N3.frac (8554266911311850879366530808124876483070561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1258423d50102da5
  have hBridge2 : q11EdgeS003G018082P05AtanP1 = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ea6ecfa433f120
  have hBridge3 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge10 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2924767838874027772081 : Int) * (2924767838874027772081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8554266911311850879366530808124876483070561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05AtanP1 * (q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (8554266911311850879366530808124876483070561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8554266911311850879366530808124876483070561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8554266911311850879366530808124876483070561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P05AtanP1 * (q11EdgeS003G018082P05AtanDown ^ 2)) = q11EdgeS003G018082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05AtanDown ^ 2) 1 q11EdgeS003G018082P05AtanP1 q11EdgeS003G018082P05AtanP2 q11EdgeS003G018082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2196646b87c099f6 : q11EdgeS003G018082P05AtanP3 = N3.frac (25019244747349166690503361362345017440230762583148591144748807441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanP3_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP3 = N3.frac (25019244747349166690503361362345017440230762583148591144748807441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2196646b87c099f6
  have hBridge2 : q11EdgeS003G018082P05AtanP2 = N3.frac (8554266911311850879366530808124876483070561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1258423d50102da5
  have hBridge3 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge10 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8554266911311850879366530808124876483070561 : Int) * (2924767838874027772081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25019244747349166690503361362345017440230762583148591144748807441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05AtanP2 * (q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (25019244747349166690503361362345017440230762583148591144748807441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25019244747349166690503361362345017440230762583148591144748807441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25019244747349166690503361362345017440230762583148591144748807441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P05AtanP2 * (q11EdgeS003G018082P05AtanDown ^ 2)) = q11EdgeS003G018082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05AtanDown ^ 2) 2 q11EdgeS003G018082P05AtanP2 q11EdgeS003G018082P05AtanP3 q11EdgeS003G018082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_599928fada65dc67 : q11EdgeS003G018082P05AtanP4 = N3.frac (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanP4_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP4 = N3.frac (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_599928fada65dc67
  have hBridge2 : q11EdgeS003G018082P05AtanP3 = N3.frac (25019244747349166690503361362345017440230762583148591144748807441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2196646b87c099f6
  have hBridge3 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge10 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25019244747349166690503361362345017440230762583148591144748807441 : Int) * (2924767838874027772081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05AtanP3 * (q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P05AtanP3 * (q11EdgeS003G018082P05AtanDown ^ 2)) = q11EdgeS003G018082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05AtanDown ^ 2) 3 q11EdgeS003G018082P05AtanP3 q11EdgeS003G018082P05AtanP4 q11EdgeS003G018082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_74330447b1bda5fb : q11EdgeS003G018082P05AtanP5 = N3.frac (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanP5_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP5 = N3.frac (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74330447b1bda5fb
  have hBridge2 : q11EdgeS003G018082P05AtanP4 = N3.frac (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_599928fada65dc67
  have hBridge3 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge10 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73175482389964793238159985236571120260708094260342783154241934224710648108038904854721 : Int) * (2924767838874027772081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05AtanP4 * (q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P05AtanP4 * (q11EdgeS003G018082P05AtanDown ^ 2)) = q11EdgeS003G018082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05AtanDown ^ 2) 4 q11EdgeS003G018082P05AtanP4 q11EdgeS003G018082P05AtanP5 q11EdgeS003G018082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_891ecdfd62af405d : q11EdgeS003G018082P05AtanP6 = N3.frac (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanP6_exact : (q11EdgeS003G018082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P05AtanP6 = N3.frac (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_891ecdfd62af405d
  have hBridge2 : q11EdgeS003G018082P05AtanP5 = N3.frac (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74330447b1bda5fb
  have hBridge3 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54081122759 : Int) * (-54081122759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2924767838874027772081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P05AtanDown ^ 2) = (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanDown) := pow_two q11EdgeS003G018082P05AtanDown
  have hBridge10 : (q11EdgeS003G018082P05AtanDown ^ 2) = N3.frac (2924767838874027772081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214021297488261805059543576584454819466313317164095986534785748843014143997415729954576865059440930604844401 : Int) * (2924767838874027772081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P05AtanP5 * (q11EdgeS003G018082P05AtanDown ^ 2)) = N3.frac (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P05AtanP5 * (q11EdgeS003G018082P05AtanDown ^ 2)) = q11EdgeS003G018082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P05AtanDown ^ 2) 5 q11EdgeS003G018082P05AtanP5 q11EdgeS003G018082P05AtanP6 q11EdgeS003G018082P05AtanP5_exact hBridge19
def q11EdgeS003G018082P05AtanSeries : QI := ⟨((-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671 : Rat) / (45045 * 2 ^ 520)), ((-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G018082P05AtanShifted : QI := ⟨((2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082P05AtanPositive : QI := ⟨((20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082P05AtanValue : QI := ⟨((1511789510447 : Rat) / 1099511627776), ((1511789510449 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_70e45fedef51364d : q11EdgeS003G018082P05AtanSeries.lo = N3.frac (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6bf502832ea4dc0 : q11EdgeS003G018082P05AtanSeries.hi = N3.frac (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanSeries_exact : atser q11EdgeS003G018082P05AtanRatio = q11EdgeS003G018082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P05AtanRatio q11EdgeS003G018082P05AtanDown q11EdgeS003G018082P05AtanUp q11EdgeS003G018082P05AtanH0 q11EdgeS003G018082P05AtanP6 q11EdgeS003G018082P05AtanSeries
    q11EdgeS003G018082P05AtanDown_exact q11EdgeS003G018082P05AtanUp_exact q11EdgeS003G018082P05AtanH0_exact q11EdgeS003G018082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P05AtanDown = N3.frac (-54081122759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P05AtanUp = N3.frac (-27040561379) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082P05AtanH0 = N3.frac (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8972a32badddb78e
  have hBridge7 : q11EdgeS003G018082P05AtanP6 = N3.frac (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_891ecdfd62af405d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-54081122759 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54081122758 rfl
  have hBridge11 : q11EdgeS003G018082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-54081122759 : Int) * (8940290691117638050980891837285141477250234169009093535405413376538398323716939299551806337429268468046510171279199541087733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-483500958367477934345227111815518789517852519855677140875573473649713810222175615426812712214706444499991185494492506444822152762015347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanH0) = N3.frac (-483500958367477934345227111815518789517852519855677140875573473649713810222175615426812712214706444499991185494492506444822152762015347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P05AtanDown) = N3.frac (54081122759) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54081122759) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54081122759 : Int) * (625962607727758867783529114479143752528014959868786207793457978632226042810671157785272205698461944790807321251148517591696968481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) = N3.frac (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) / (13 : Rat)) = N3.frac (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-483500958367477934345227111815518789517852519855677140875573473649713810222175615426812712214706444499991185494492506444822152762015347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanH0) - (((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) / (13 : Rat))) = N3.frac (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-483500958367477934345227111815518789517852519855677140875573473649713810222175615426812712214706444499991185494492506444822152762015347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (33852760631068689380551888278397137625675493631252285436004083459517415534680696279365964718609219773721531315299312449617434791549114759079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7598718300925205359499324919287827968691356973946068908468510068949642676813339166651121987412788539490725956889993563002920504381677998371237474342747619671201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanH0) + (((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) / (13 : Rat))) = N3.frac (-7598718300925205359499324919287827968691356973946068908468510068949642676813339166651121987412788539490725956889993563002920504381677998371237474342747619671201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27040561379 : Int) * 1099511627776 - (-54081122759 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G018082P05AtanUp - q11EdgeS003G018082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7598718300925205359499324919287827968691356973946068908468510068949642676813339166651121987412788539490725956889993563002920504381677998371237474342747619671201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanH0) + (((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P05AtanUp - q11EdgeS003G018082P05AtanDown)) = N3.frac (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P05AtanSeries.lo = N3.frac (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70e45fedef51364d
  have hBridge53 : q11EdgeS003G018082P05AtanSeries.hi = N3.frac (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6bf502832ea4dc0
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanH0) - (((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) / (13 : Rat))) = q11EdgeS003G018082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P05AtanDown * q11EdgeS003G018082P05AtanH0) + (((-q11EdgeS003G018082P05AtanDown) * q11EdgeS003G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P05AtanUp - q11EdgeS003G018082P05AtanDown)) = q11EdgeS003G018082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dec52e19bbb74a34 : q11EdgeS003G018082P05AtanShifted.lo = N3.frac (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_736441aed93cc6e5 : q11EdgeS003G018082P05AtanShifted.hi = N3.frac (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanShifted_exact : atanS q11EdgeS003G018082P05AtanReduced = q11EdgeS003G018082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P05AtanReduced q11EdgeS003G018082P05AtanRatio q11EdgeS003G018082P05AtanIndex q11EdgeS003G018082P05AtanSeries q11EdgeS003G018082P05AtanShifted
    q11EdgeS003G018082P05AtanIndex_exact q11EdgeS003G018082P05AtanRatio_exact q11EdgeS003G018082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P05AtanSeries.lo = N3.frac (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70e45fedef51364d
  have hBridge9 : q11EdgeS003G018082P05AtanSeries.hi = N3.frac (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6bf502832ea4dc0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7598718300925205594098956092593845375915942743238232654399680933527980748321637541106811642750013755496861456851886594893132519405913274220060579778112900088671 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P05AtanSeries.lo) = N3.frac (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7598718300784586196050341049225243921475323797703623305132166443459191951567014296675985645054469351078230961049099158890556743053352544306763933531125778693281 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P05AtanSeries.hi) = N3.frac (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P05AtanShifted.lo = N3.frac (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dec52e19bbb74a34
  have hBridge21 : q11EdgeS003G018082P05AtanShifted.hi = N3.frac (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_736441aed93cc6e5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P05AtanSeries.lo) = q11EdgeS003G018082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P05AtanSeries.hi) = q11EdgeS003G018082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_57661431d80b5bd2 : q11EdgeS003G018082P05AtanPositive.lo = N3.frac (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a4bf2c6dc8fac7c : q11EdgeS003G018082P05AtanPositive.hi = N3.frac (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P05AtanPositive_exact : atanP q11EdgeS003G018082P05AtanMagnitude = q11EdgeS003G018082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P05AtanMagnitude q11EdgeS003G018082P05AtanReduced q11EdgeS003G018082P05AtanShifted q11EdgeS003G018082P05AtanPositive
    q11EdgeS003G018082P05AtanReduced_exact q11EdgeS003G018082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P05AtanMagnitude = N3.frac (3784427442991343689613) (750732663675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt7 : (1 : Int) * 750732663675000000000 < (3784427442991343689613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3033694779316343689612 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P05AtanShifted.lo = N3.frac (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dec52e19bbb74a34
  have hBridge24 : q11EdgeS003G018082P05AtanShifted.hi = N3.frac (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_736441aed93cc6e5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2887537198306059793851706421115002660809909808734558783272078574399409273936366140209318993274839645716415205662991988990560436170178476646771385146505302904790510063983316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P05AtanShifted.hi) = N3.frac (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2887537198292649282991469313459555199772085305119252815298425143158970432219523789158957475331296037881933852397574636654484835670148914157874175388086804139233469171918909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P05AtanShifted.lo) = N3.frac (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P05AtanPositive.lo = N3.frac (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57661431d80b5bd2
  have hBridge46 : q11EdgeS003G018082P05AtanPositive.hi = N3.frac (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4bf2c6dc8fac7c
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P05AtanShifted.hi) = q11EdgeS003G018082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P05AtanShifted.lo) = q11EdgeS003G018082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P05AtanValue_exact : atanI q11EdgeS003G018082P05AtanArgument = q11EdgeS003G018082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P05AtanArgument q11EdgeS003G018082P05AtanMagnitude q11EdgeS003G018082P05AtanPositive q11EdgeS003G018082P05AtanValue
    q11EdgeS003G018082P05AtanMagnitude_exact q11EdgeS003G018082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P05AtanArgument = N3.frac (3784427442991343689613) (750732663675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt7 : (0 : Int) * 750732663675000000000 ≤ (3784427442991343689613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3784427442991343689613 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P05AtanPositive.lo = N3.frac (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57661431d80b5bd2
  have hBridge10 : q11EdgeS003G018082P05AtanPositive.hi = N3.frac (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a4bf2c6dc8fac7c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1511789510447 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11134803686613624242705684207075579354139501860146337170716999995672389907580648668772263118978541671182905243877503370924037511932533375877927968158493507272957197164899991552 rfl
  have hInt13 : (20273835780154437136121262206750395796119523005197367774615703752273207880248335512399286954425047705770261620334861105419668779289553618760332386832109641238694409668162695377 : Int) * 1099511627776 < ((1511789510447 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3610184306654546810768728782284341027020362236254648173510485971916644778324207863699427011903493604703263824775090968936981620178407377130790384367850684727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P05AtanPositive.lo) = N3.frac (1511789510447) 1099511627776 := root129_rdn_cert (1511789510447 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1511789510449 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11134828399653910210869772482540700080349920651858562968916049615954117007153697612215305755235360587094967674386783712441981656440040189280341204576573376413317128443444330495 rfl
  have hInt17 : (20273835780167847647055224254372184112424719573759473344495156503995651648686315293287593645798115596267101424254688634135175225132846152948534692251082843769295042322858823471 : Int) * 1099511627776 ≤ (1511789510449 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3610159593614260842604640506819220300809943444542422375311436351634917678751158920256384375646674688791201394265810627419037475670900563728377147949770815586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G018082P05AtanPositive.hi) = N3.frac (1511789510449) 1099511627776 := root129_rup_cert (1511789510449 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P05AtanValue.lo = N3.frac (1511789510447) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082P05AtanValue.hi = N3.frac (1511789510449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1511789510447 : Int) * 1099511627776 = (1511789510447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P05AtanPositive.lo) = q11EdgeS003G018082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1511789510449 : Int) * 1099511627776 = (1511789510449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P05AtanPositive.hi) = q11EdgeS003G018082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P05 : EV := ⟨⟨((-253940669923 : Rat) / 549755813888), ((-126970334961 : Rat) / 274877906944)⟩, ⟨((458334969165 : Rat) / 1099511627776), ((916669938331 : Rat) / 2199023255552)⟩, ⟨((1511789510447 : Rat) / 1099511627776), ((1511789510449 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082P05AtU_exact : edge q11EdgeS003G018082P05U q11EdgeS003G018082Y = q11EdgeS003G018082P05 := by
  refine q11Edge082_exact q11EdgeS003G018082P05U q11EdgeS003G018082Y q11EdgeS003G018082P05LogArgument q11EdgeS003G018082P05AtanArgument q11EdgeS003G018082P05LogValue q11EdgeS003G018082P05AtanValue q11EdgeS003G018082P05
    q11EdgeS003G018082P05LogArgument_exact q11EdgeS003G018082P05AtanArgument_exact q11EdgeS003G018082P05LogValue_exact q11EdgeS003G018082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P05U = N3.frac (3784427442991343689613) (2542989228451674122500) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (2542989228451674122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2542989228451674122499 rfl
  have hInt18 : (0 : Int) * 2542989228451674122500 ≤ (3784427442991343689613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3784427442991343689613 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P05LogValue.lo = N3.frac (458334969165) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G018082P05LogValue.hi = N3.frac (916669938331) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (458334969165 : Int) * (1099511627776 : Int) = (458334969165 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) = N3.frac (458334969165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (916669938331 : Int) * (2199023255552 : Int) = (916669938331 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) = N3.frac (916669938331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P05AtanValue.lo = N3.frac (1511789510447) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082P05AtanValue.hi = N3.frac (1511789510449) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((458334969165 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-641176658611 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) - (1 : Rat)) = N3.frac (-641176658611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3784427442991343689613 : Int) * (-641176658611 : Int) * (2796046225991734546582271426560000 : Int) = (-2426486542652960437503163647707543 : Int) * 2542989228451674122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2426486542652960437503163647707543) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1511789510447 : Int) * (8737644456224170458069598208 : Int) = (3546718019043126718477265625 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.lo) = N3.frac (3546718019043126718477265625) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2426486542652960437503163647707543 : Int) * 8737644456224170458069598208 + (3546718019043126718477265625 : Int) * 2796046225991734546582271426560000) * (2796046225991734546582271426560000 : Int) = (-1291536776559159887590438647707543 : Int) * 2796046225991734546582271426560000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.lo)) = N3.frac (-1291536776559159887590438647707543) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((916669938331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1282353317221 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1282353317221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3784427442991343689613 : Int) * (-1282353317221 : Int) * (5592092451983469093164542853120000 : Int) = (-4852973085302136447563335951725473 : Int) * 2542989228451674122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4852973085302136447563335951725473) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1511789510449 : Int) * (8737644456224170458069598208 : Int) = (3546718019047818797625234375 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.hi) = N3.frac (3546718019047818797625234375) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4852973085302136447563335951725473 : Int) * 8737644456224170458069598208 + (3546718019047818797625234375 : Int) * 5592092451983469093164542853120000) * (5592092451983469093164542853120000 : Int) = (-2583073553111532417083185951725473 : Int) * 5592092451983469093164542853120000 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.hi)) = N3.frac (-2583073553111532417083185951725473) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2796046225991734546582271426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-507881339846 : Int) * 2796046225991734546582271426560000 ≤ (-1291536776559159887590438647707543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 903963272160932236553775986245632 rfl
  have hInt80 : (-1291536776559159887590438647707543 : Int) * 1099511627776 < ((-507881339846 : Int)+1) * 2796046225991734546582271426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892082953830802310028495440314367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.lo))) = N3.frac (-507881339846) 1099511627776 := root129_rdn_cert (-507881339846 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5592092451983469093164542853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-507881339844 : Int)-1) * 5592092451983469093164542853120000 < (-2583073553111532417083185951725473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3678613242629619507734064452861951 rfl
  have hInt84 : (-2583073553111532417083185951725473 : Int) * 1099511627776 ≤ (-507881339844 : Int) * 5592092451983469093164542853120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1913479209353849585430478400258048 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.hi))) = N3.frac (-507881339844) 1099511627776 := root129_rup_cert (-507881339844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P05.g.lo = N3.frac (-253940669923) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-507881339846 : Int) * 549755813888 = (-253940669923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.lo))) = q11EdgeS003G018082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P05.g.hi = N3.frac (-126970334961) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-507881339844 : Int) * 274877906944 = (-126970334961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P05AtanValue.hi))) = q11EdgeS003G018082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P05.l.lo = N3.frac (458334969165) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (458334969165 : Int) * 1099511627776 = (458334969165 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.lo) = q11EdgeS003G018082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P05.l.hi = N3.frac (916669938331) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (916669938331 : Int) * 2199023255552 = (916669938331 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P05LogValue.hi) = q11EdgeS003G018082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P05.a.lo = N3.frac (1511789510447) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1511789510447 : Int) * 1099511627776 = (1511789510447 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082P05AtanValue.lo = q11EdgeS003G018082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P05.a.hi = N3.frac (1511789510449) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1511789510449 : Int) * 1099511627776 = (1511789510449 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082P05AtanValue.hi = q11EdgeS003G018082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P05_exact : edge (q11EdgeS003G018082X - pinnedEdge 5) q11EdgeS003G018082Y = q11EdgeS003G018082P05 := by
  rw [q11EdgeS003G018082P05U_exact]
  exact q11EdgeS003G018082P05AtU_exact

end Li2Lean.P0.Q11Data
end
