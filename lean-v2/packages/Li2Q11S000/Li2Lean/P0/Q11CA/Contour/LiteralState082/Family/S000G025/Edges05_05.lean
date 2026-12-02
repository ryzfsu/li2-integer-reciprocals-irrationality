/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082P05U : Rat := ((3827519337503606714437 : Rat) / 2500956557253602502500)
def q11EdgeS000G025082P05LogArgument : Rat := ((14662444983698090653155553859364030064226969 : Rat) / 6254783701269791932062282014274262506250000)
def q11EdgeS000G025082P05AtanArgument : Rat := ((294424564423354362649 : Rat) / 8614252925000000000)
theorem q11EdgeS000G025082P05U_exact : q11EdgeS000G025082X - pinnedEdge 5 = q11EdgeS000G025082P05U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (28 : Int) * 5001913114507205005000) * (2500956557253602502500 : Int) = (3827519337503606714437 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 5) = N3.frac (3827519337503606714437) (2500956557253602502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P05U = N3.frac (3827519337503606714437) (2500956557253602502500) := rfl
  have hInt9 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827519337503606714437 : Int) * 2500956557253602502500 = (3827519337503606714437 : Int) * 2500956557253602502500 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 5) = q11EdgeS000G025082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P05LogArgument_exact : q11EdgeS000G025082P05U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P05LogArgument := by
  have hBridge1 : q11EdgeS000G025082P05U = N3.frac (3827519337503606714437) (2500956557253602502500) := rfl
  have hInt2 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827519337503606714437 : Int) * (3827519337503606714437 : Int) * (6254783701269791932062282014274262506250000 : Int) = (14649904278964048444754928859364030064226969 : Int) * 2500956557253602502500 * 2500956557253602502500 := rfl
  have hBridge6 : (q11EdgeS000G025082P05U * q11EdgeS000G025082P05U) = N3.frac (14649904278964048444754928859364030064226969) (6254783701269791932062282014274262506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05U ^ 2) = (q11EdgeS000G025082P05U * q11EdgeS000G025082P05U) := pow_two q11EdgeS000G025082P05U
  have hBridge8 : (q11EdgeS000G025082P05U ^ 2) = N3.frac (14649904278964048444754928859364030064226969) (6254783701269791932062282014274262506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14649904278964048444754928859364030064226969 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 6254783701269791932062282014274262506250000) * (6254783701269791932062282014274262506250000 : Int) = (14662444983698090653155553859364030064226969 : Int) * 6254783701269791932062282014274262506250000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P05U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (14662444983698090653155553859364030064226969) (6254783701269791932062282014274262506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P05LogArgument = N3.frac (14662444983698090653155553859364030064226969) (6254783701269791932062282014274262506250000) := rfl
  have hInt23 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14662444983698090653155553859364030064226969 : Int) * 6254783701269791932062282014274262506250000 = (14662444983698090653155553859364030064226969 : Int) * 6254783701269791932062282014274262506250000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P05U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P05AtanArgument_exact : q11EdgeS000G025082P05U / q11EdgeS000G025082Y = q11EdgeS000G025082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P05U = N3.frac (3827519337503606714437) (2500956557253602502500) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8614252925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827519337503606714437 : Int) * 1000382622901441001 * (8614252925000000000 : Int) = (294424564423354362649 : Int) * 2500956557253602502500 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P05U / q11EdgeS000G025082Y) = N3.frac (294424564423354362649) (8614252925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P05AtanArgument = N3.frac (294424564423354362649) (8614252925000000000) := rfl
  have hInt10 : (8614252925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8614252925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294424564423354362649 : Int) * 8614252925000000000 = (294424564423354362649 : Int) * 8614252925000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P05U / q11EdgeS000G025082Y) = q11EdgeS000G025082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P05LogK : Int := 1
def q11EdgeS000G025082P05LogDown : Rat := ((1288735911677 : Rat) / 1099511627776)
def q11EdgeS000G025082P05LogUp : Rat := ((644367955839 : Rat) / 549755813888)
def q11EdgeS000G025082P05LogY : Rat := ((189224283901 : Rat) / 2388247539453)
theorem q11EdgeS000G025082P05LogK_exact : logRed q11EdgeS000G025082P05LogArgument = q11EdgeS000G025082P05LogK := by
  have hBridge1 : q11EdgeS000G025082P05LogArgument = N3.frac (14662444983698090653155553859364030064226969) (6254783701269791932062282014274262506250000) := rfl
  have hInt2 : (6254783701269791932062282014274262506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (273719260517572458639700578772287094259129 : Int) * 14662444983698090653155553859364030064226969 + (-641651860399691644228774530343273916542185 : Int) * 6254783701269791932062282014274262506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P05LogArgument.num = (14662444983698090653155553859364030064226969 : Int) ∧ q11EdgeS000G025082P05LogArgument.den = (6254783701269791932062282014274262506250000 : Nat) := N3.canonical hInt2 (273719260517572458639700578772287094259129) (-641651860399691644228774530343273916542185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14662444983698090653155553859364030064226969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14662444983698090653155553859364030064226969 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14662444983698090653155553859364030064226969 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6254783701269791932062282014274262506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6254783701269791932062282014274262506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6254783701269791932062282014274262506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12509567402539583864124564028548525012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14662444983698090653155553859364030064226969 : Int) * 1 * (12509567402539583864124564028548525012500000 : Int) = (14662444983698090653155553859364030064226969 : Int) * 6254783701269791932062282014274262506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P05LogArgument / pow2z (1 : Int)) = N3.frac (14662444983698090653155553859364030064226969) (12509567402539583864124564028548525012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12509567402539583864124564028548525012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12509567402539583864124564028548525012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14662444983698090653155553859364030064226969 : Int) * 3 ≤ (4 : Int) * 12509567402539583864124564028548525012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6050934659064063497031594536102009857319093 rfl
  have hBridge42 : (q11EdgeS000G025082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12509567402539583864124564028548525012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12509567402539583864124564028548525012499999 rfl
  have hInt45 : (2 : Int) * 12509567402539583864124564028548525012500000 ≤ (14662444983698090653155553859364030064226969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18968200146015104231217533520995040167680907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14662444983698090653155553859364030064226969 : Int) - (Nat.log2 6254783701269791932062282014274262506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G025082P05LogDown_exact : rdn (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK) = q11EdgeS000G025082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogArgument = N3.frac (14662444983698090653155553859364030064226969) (6254783701269791932062282014274262506250000) := rfl
  have hInt10 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12509567402539583864124564028548525012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14662444983698090653155553859364030064226969 : Int) * 1 * (12509567402539583864124564028548525012500000 : Int) = (14662444983698090653155553859364030064226969 : Int) * 6254783701269791932062282014274262506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK) = N3.frac (14662444983698090653155553859364030064226969) (12509567402539583864124564028548525012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12509567402539583864124564028548525012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288735911677 : Int) * 12509567402539583864124564028548525012500000 ≤ (14662444983698090653155553859364030064226969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5201981981505538022540439043771191346190944 rfl
  have hInt18 : (14662444983698090653155553859364030064226969 : Int) * 1099511627776 < ((1288735911677 : Int)+1) * 12509567402539583864124564028548525012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7307585421034045841584124984777333666309055 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK)) = N3.frac (1288735911677) 1099511627776 := root129_rdn_cert (1288735911677 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P05LogDown = N3.frac (1288735911677) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288735911677 : Int) * 1099511627776 = (1288735911677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK)) = q11EdgeS000G025082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P05LogUp_exact : rup (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK) = q11EdgeS000G025082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogArgument = N3.frac (14662444983698090653155553859364030064226969) (6254783701269791932062282014274262506250000) := rfl
  have hInt10 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12509567402539583864124564028548525012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14662444983698090653155553859364030064226969 : Int) * 1 * (12509567402539583864124564028548525012500000 : Int) = (14662444983698090653155553859364030064226969 : Int) * 6254783701269791932062282014274262506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK) = N3.frac (14662444983698090653155553859364030064226969) (12509567402539583864124564028548525012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12509567402539583864124564028548525012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288735911678 : Int)-1) * 12509567402539583864124564028548525012500000 < (14662444983698090653155553859364030064226969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5201981981505538022540439043771191346190943 rfl
  have hInt18 : (14662444983698090653155553859364030064226969 : Int) * 1099511627776 ≤ (1288735911678 : Int) * 12509567402539583864124564028548525012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7307585421034045841584124984777333666309056 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK)) = N3.frac (1288735911678) 1099511627776 := root129_rup_cert (1288735911678 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P05LogUp = N3.frac (644367955839) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288735911678 : Int) * 549755813888 = (644367955839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P05LogArgument / pow2z q11EdgeS000G025082P05LogK)) = q11EdgeS000G025082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P05LogY_exact : logCoordinate q11EdgeS000G025082P05LogDown = q11EdgeS000G025082P05LogY := by
  have hBridge1 : q11EdgeS000G025082P05LogDown = N3.frac (1288735911677) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288735911677 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189224283901 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P05LogDown - (1 : Rat)) = N3.frac (189224283901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288735911677 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388247539453 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P05LogDown + (1 : Rat)) = N3.frac (2388247539453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189224283901 : Int) * 1099511627776 * (2388247539453 : Int) = (189224283901 : Int) * 1099511627776 * (2388247539453 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P05LogDown - (1 : Rat)) / (q11EdgeS000G025082P05LogDown + (1 : Rat))) = N3.frac (189224283901) (2388247539453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P05LogDown = ((q11EdgeS000G025082P05LogDown - (1 : Rat)) / (q11EdgeS000G025082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P05LogDown = N3.frac (189224283901) (2388247539453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt23 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189224283901 : Int) * 2388247539453 = (189224283901 : Int) * 2388247539453 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P05LogDown = q11EdgeS000G025082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P05LogH0 : Rat := ((2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868 : Rat) / 2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865)
def q11EdgeS000G025082P05LogH1 : Rat := ((136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603 : Rat) / 407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985)
def q11EdgeS000G025082P05LogH2 : Rat := ((14352227279756918435954522136074343642766860254691194109874224316310762362208 : Rat) / 71439229745956855130760366626130891738466802542407543023695583487658702936665)
def q11EdgeS000G025082P05LogH3 : Rat := ((359613678848868988179128560496168551408637358799975 : Rat) / 2505002023832132840153677709397573849661880594617437)
def q11EdgeS000G025082P05LogH4 : Rat := ((7007026874810779215214612 : Rat) / 62740989406736396706931299)
def q11EdgeS000G025082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P05LogP1 : Rat := ((35805829617846247777801 : Rat) / 5703726309703308791539209)
def q11EdgeS000G025082P05LogP2 : Rat := ((1282057434622235574181131097165867130668395601 : Rat) / 32532493816001725196801009212955504541063384345681)
def q11EdgeS000G025082P05LogP3 : Rat := ((45905130064376821983828062056014821550014520284593672690168213853401 : Rat) / 185556440898589234105871082145794523996017668941318293568040476591321306329)
def q11EdgeS000G025082P05LogP4 : Rat := ((1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201 : Rat) / 1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761)
def q11EdgeS000G025082P05LogP5 : Rat := ((58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001 : Rat) / 6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049)
def q11EdgeS000G025082P05LogP6 : Rat := ((2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801 : Rat) / 34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241)
theorem q11EdgeS000G025082P05LogH6_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 6 0 = q11EdgeS000G025082P05LogH6 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P05LogH5_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 5 1 = q11EdgeS000G025082P05LogH5 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35805829617846247777801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5703726309703308791539209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH6)) = q11EdgeS000G025082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 5 0 q11EdgeS000G025082P05LogH6 q11EdgeS000G025082P05LogH5 q11EdgeS000G025082P05LogH6_exact hBridge32
theorem q11EdgeS000G025082P05LogH4_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 4 2 = q11EdgeS000G025082P05LogH4 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH4 = N3.frac (7007026874810779215214612) (62740989406736396706931299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62740989406736396706931299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35805829617846247777801 : Int) * (1 : Int) * (62740989406736396706931299 : Int) = (35805829617846247777801 : Int) * 5703726309703308791539209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH5) = N3.frac (35805829617846247777801) (62740989406736396706931299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62740989406736396706931299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62740989406736396706931299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62740989406736396706931299 + (35805829617846247777801 : Int) * 9) * (62740989406736396706931299 : Int) = (7007026874810779215214612 : Int) * 9 * 62740989406736396706931299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH5)) = N3.frac (7007026874810779215214612) (62740989406736396706931299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62740989406736396706931299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62740989406736396706931299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7007026874810779215214612 : Int) * 62740989406736396706931299 = (7007026874810779215214612 : Int) * 62740989406736396706931299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH5)) = q11EdgeS000G025082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 4 1 q11EdgeS000G025082P05LogH5 q11EdgeS000G025082P05LogH4 q11EdgeS000G025082P05LogH5_exact hBridge32
theorem q11EdgeS000G025082P05LogH3_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 3 3 = q11EdgeS000G025082P05LogH3 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH3 = N3.frac (359613678848868988179128560496168551408637358799975) (2505002023832132840153677709397573849661880594617437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P05LogH4 = N3.frac (7007026874810779215214612) (62740989406736396706931299) := rfl
  have hInt19 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62740989406736396706931299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357857431976018977164811101342510549951697227802491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35805829617846247777801 : Int) * (7007026874810779215214612 : Int) * (357857431976018977164811101342510549951697227802491 : Int) = (250892410407144430616779879094000208134304428212 : Int) * 5703726309703308791539209 * 62740989406736396706931299 := rfl
  have hBridge23 : ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH4) = N3.frac (250892410407144430616779879094000208134304428212) (357857431976018977164811101342510549951697227802491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357857431976018977164811101342510549951697227802491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2505002023832132840153677709397573849661880594617437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357857431976018977164811101342510549951697227802491 + (250892410407144430616779879094000208134304428212 : Int) * 7) * (2505002023832132840153677709397573849661880594617437 : Int) = (359613678848868988179128560496168551408637358799975 : Int) * 7 * 357857431976018977164811101342510549951697227802491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH4)) = N3.frac (359613678848868988179128560496168551408637358799975) (2505002023832132840153677709397573849661880594617437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2505002023832132840153677709397573849661880594617437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2505002023832132840153677709397573849661880594617437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359613678848868988179128560496168551408637358799975 : Int) * 2505002023832132840153677709397573849661880594617437 = (359613678848868988179128560496168551408637358799975 : Int) * 2505002023832132840153677709397573849661880594617437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH4)) = q11EdgeS000G025082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 3 2 q11EdgeS000G025082P05LogH4 q11EdgeS000G025082P05LogH3 q11EdgeS000G025082P05LogH4_exact hBridge32
theorem q11EdgeS000G025082P05LogH2_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 2 4 = q11EdgeS000G025082P05LogH2 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH2 = N3.frac (14352227279756918435954522136074343642766860254691194109874224316310762362208) (71439229745956855130760366626130891738466802542407543023695583487658702936665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P05LogH3 = N3.frac (359613678848868988179128560496168551408637358799975) (2505002023832132840153677709397573849661880594617437) := rfl
  have hInt19 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2505002023832132840153677709397573849661880594617437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14287845949191371026152073325226178347693360508481508604739116697531740587333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35805829617846247777801 : Int) * (359613678848868988179128560496168551408637358799975 : Int) * (14287845949191371026152073325226178347693360508481508604739116697531740587333 : Int) = (12876266113109481960489762169633059014699949241937101027021523755804354975 : Int) * 5703726309703308791539209 * 2505002023832132840153677709397573849661880594617437 := rfl
  have hBridge23 : ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH3) = N3.frac (12876266113109481960489762169633059014699949241937101027021523755804354975) (14287845949191371026152073325226178347693360508481508604739116697531740587333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14287845949191371026152073325226178347693360508481508604739116697531740587333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71439229745956855130760366626130891738466802542407543023695583487658702936665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14287845949191371026152073325226178347693360508481508604739116697531740587333 + (12876266113109481960489762169633059014699949241937101027021523755804354975 : Int) * 5) * (71439229745956855130760366626130891738466802542407543023695583487658702936665 : Int) = (14352227279756918435954522136074343642766860254691194109874224316310762362208 : Int) * 5 * 14287845949191371026152073325226178347693360508481508604739116697531740587333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH3)) = N3.frac (14352227279756918435954522136074343642766860254691194109874224316310762362208) (71439229745956855130760366626130891738466802542407543023695583487658702936665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71439229745956855130760366626130891738466802542407543023695583487658702936665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71439229745956855130760366626130891738466802542407543023695583487658702936665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14352227279756918435954522136074343642766860254691194109874224316310762362208 : Int) * 71439229745956855130760366626130891738466802542407543023695583487658702936665 = (14352227279756918435954522136074343642766860254691194109874224316310762362208 : Int) * 71439229745956855130760366626130891738466802542407543023695583487658702936665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH3)) = q11EdgeS000G025082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 2 3 q11EdgeS000G025082P05LogH3 q11EdgeS000G025082P05LogH2 q11EdgeS000G025082P05LogH3_exact hBridge32
theorem q11EdgeS000G025082P05LogH1_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 1 5 = q11EdgeS000G025082P05LogH1 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH1 = N3.frac (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603) (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P05LogH2 = N3.frac (14352227279756918435954522136074343642766860254691194109874224316310762362208) (71439229745956855130760366626130891738466802542407543023695583487658702936665) := rfl
  have hInt19 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71439229745956855130760366626130891738466802542407543023695583487658702936665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35805829617846247777801 : Int) * (14352227279756918435954522136074343642766860254691194109874224316310762362208 : Int) * (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) = (513893404615581155136742929742814960615967089778943208126088785070825673723882669081894709463744608 : Int) * 5703726309703308791539209 * 71439229745956855130760366626130891738466802542407543023695583487658702936665 := rfl
  have hBridge23 : ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH2) = N3.frac (513893404615581155136742929742814960615967089778943208126088785070825673723882669081894709463744608) (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 + (513893404615581155136742929742814960615967089778943208126088785070825673723882669081894709463744608 : Int) * 3) * (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) = (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603 : Int) * 3 * 407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH2)) = N3.frac (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603) (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603 : Int) * 407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 = (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603 : Int) * 407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH2)) = q11EdgeS000G025082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 1 4 q11EdgeS000G025082P05LogH2 q11EdgeS000G025082P05LogH1 q11EdgeS000G025082P05LogH2_exact hBridge32
theorem q11EdgeS000G025082P05LogH0_exact : hsum (q11EdgeS000G025082P05LogY ^ 2) 0 6 = q11EdgeS000G025082P05LogH0 := by
  have hBridge1 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt2 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge6 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge8 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P05LogH0 = N3.frac (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868) (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P05LogH1 = N3.frac (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603) (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985) := rfl
  have hInt19 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35805829617846247777801 : Int) * (136337164820266694264916865213813883076304927752672402687274499248747417271617348962180552134060810603 : Int) * (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) = (4881665294134690706110283700105432340562531090331008653867528527922889989226881352759912894491611172602713218265989488824003 : Int) * 5703726309703308791539209 * 407469814246953339329340366852213204347066881988680378437445231391029774793680398879295972273791197985 := rfl
  have hBridge23 : ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH1) = N3.frac (4881665294134690706110283700105432340562531090331008653867528527922889989226881352759912894491611172602713218265989488824003) (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 + (4881665294134690706110283700105432340562531090331008653867528527922889989226881352759912894491611172602713218265989488824003 : Int) * 1) * (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) = (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868 : Int) * 1 * 2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH1)) = N3.frac (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868) (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868 : Int) * 2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 = (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868 : Int) * 2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P05LogY ^ 2) * q11EdgeS000G025082P05LogH1)) = q11EdgeS000G025082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 0 5 q11EdgeS000G025082P05LogH1 q11EdgeS000G025082P05LogH0 q11EdgeS000G025082P05LogH1_exact hBridge32
theorem q11EdgeS000G025082P05LogP0_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P05LogP0 := by
  have hBridge1 : q11EdgeS000G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P05LogP1_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P05LogP1 := by
  have hBridge1 : q11EdgeS000G025082P05LogP1 = N3.frac (35805829617846247777801) (5703726309703308791539209) := rfl
  have hBridge2 : q11EdgeS000G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt4 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge8 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge10 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35805829617846247777801 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 1 * 5703726309703308791539209 := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogP0 * (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35805829617846247777801 : Int) * 5703726309703308791539209 = (35805829617846247777801 : Int) * 5703726309703308791539209 := rfl
  have hBridge19 : (q11EdgeS000G025082P05LogP0 * (q11EdgeS000G025082P05LogY ^ 2)) = q11EdgeS000G025082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 0 q11EdgeS000G025082P05LogP0 q11EdgeS000G025082P05LogP1 q11EdgeS000G025082P05LogP0_exact hBridge19
theorem q11EdgeS000G025082P05LogP2_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P05LogP2 := by
  have hBridge1 : q11EdgeS000G025082P05LogP2 = N3.frac (1282057434622235574181131097165867130668395601) (32532493816001725196801009212955504541063384345681) := rfl
  have hBridge2 : q11EdgeS000G025082P05LogP1 = N3.frac (35805829617846247777801) (5703726309703308791539209) := rfl
  have hBridge3 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt4 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge8 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge10 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge9.trans hBridge8
  have hInt11 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32532493816001725196801009212955504541063384345681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35805829617846247777801 : Int) * (35805829617846247777801 : Int) * (32532493816001725196801009212955504541063384345681 : Int) = (1282057434622235574181131097165867130668395601 : Int) * 5703726309703308791539209 * 5703726309703308791539209 := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogP1 * (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (1282057434622235574181131097165867130668395601) (32532493816001725196801009212955504541063384345681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32532493816001725196801009212955504541063384345681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32532493816001725196801009212955504541063384345681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1282057434622235574181131097165867130668395601 : Int) * 32532493816001725196801009212955504541063384345681 = (1282057434622235574181131097165867130668395601 : Int) * 32532493816001725196801009212955504541063384345681 := rfl
  have hBridge19 : (q11EdgeS000G025082P05LogP1 * (q11EdgeS000G025082P05LogY ^ 2)) = q11EdgeS000G025082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 1 q11EdgeS000G025082P05LogP1 q11EdgeS000G025082P05LogP2 q11EdgeS000G025082P05LogP1_exact hBridge19
theorem q11EdgeS000G025082P05LogP3_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P05LogP3 := by
  have hBridge1 : q11EdgeS000G025082P05LogP3 = N3.frac (45905130064376821983828062056014821550014520284593672690168213853401) (185556440898589234105871082145794523996017668941318293568040476591321306329) := rfl
  have hBridge2 : q11EdgeS000G025082P05LogP2 = N3.frac (1282057434622235574181131097165867130668395601) (32532493816001725196801009212955504541063384345681) := rfl
  have hBridge3 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt4 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge8 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge10 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge9.trans hBridge8
  have hInt11 : (32532493816001725196801009212955504541063384345681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185556440898589234105871082145794523996017668941318293568040476591321306329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1282057434622235574181131097165867130668395601 : Int) * (35805829617846247777801 : Int) * (185556440898589234105871082145794523996017668941318293568040476591321306329 : Int) = (45905130064376821983828062056014821550014520284593672690168213853401 : Int) * 32532493816001725196801009212955504541063384345681 * 5703726309703308791539209 := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogP2 * (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (45905130064376821983828062056014821550014520284593672690168213853401) (185556440898589234105871082145794523996017668941318293568040476591321306329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185556440898589234105871082145794523996017668941318293568040476591321306329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185556440898589234105871082145794523996017668941318293568040476591321306329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45905130064376821983828062056014821550014520284593672690168213853401 : Int) * 185556440898589234105871082145794523996017668941318293568040476591321306329 = (45905130064376821983828062056014821550014520284593672690168213853401 : Int) * 185556440898589234105871082145794523996017668941318293568040476591321306329 := rfl
  have hBridge19 : (q11EdgeS000G025082P05LogP2 * (q11EdgeS000G025082P05LogY ^ 2)) = q11EdgeS000G025082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 2 q11EdgeS000G025082P05LogP2 q11EdgeS000G025082P05LogP3 q11EdgeS000G025082P05LogP2_exact hBridge19
theorem q11EdgeS000G025082P05LogP4_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P05LogP4 := by
  have hBridge1 : q11EdgeS000G025082P05LogP4 = N3.frac (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201) (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761) := rfl
  have hBridge2 : q11EdgeS000G025082P05LogP3 = N3.frac (45905130064376821983828062056014821550014520284593672690168213853401) (185556440898589234105871082145794523996017668941318293568040476591321306329) := rfl
  have hBridge3 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt4 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge8 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge10 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge9.trans hBridge8
  have hInt11 : (185556440898589234105871082145794523996017668941318293568040476591321306329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45905130064376821983828062056014821550014520284593672690168213853401 : Int) * (35805829617846247777801 : Int) * (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 : Int) = (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201 : Int) * 185556440898589234105871082145794523996017668941318293568040476591321306329 * 5703726309703308791539209 := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogP3 * (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201) (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201 : Int) * 1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 = (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201 : Int) * 1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 := rfl
  have hBridge19 : (q11EdgeS000G025082P05LogP3 * (q11EdgeS000G025082P05LogY ^ 2)) = q11EdgeS000G025082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 3 q11EdgeS000G025082P05LogP3 q11EdgeS000G025082P05LogP4 q11EdgeS000G025082P05LogP3_exact hBridge19
theorem q11EdgeS000G025082P05LogP5_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P05LogP5 := by
  have hBridge1 : q11EdgeS000G025082P05LogP5 = N3.frac (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001) (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049) := rfl
  have hBridge2 : q11EdgeS000G025082P05LogP4 = N3.frac (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201) (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761) := rfl
  have hBridge3 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt4 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge8 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge10 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge9.trans hBridge8
  have hInt11 : (1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1643671265670147843543532281076674472320646627108770748590549529914375214531742939436151201 : Int) * (35805829617846247777801 : Int) * (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 : Int) = (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001 : Int) * 1058363153888190491764520433382371959343030862308260723214143458158518895568001036050119408503353761 * 5703726309703308791539209 := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogP4 * (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001) (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001 : Int) * 6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 = (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001 : Int) * 6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 := rfl
  have hBridge19 : (q11EdgeS000G025082P05LogP4 * (q11EdgeS000G025082P05LogY ^ 2)) = q11EdgeS000G025082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 4 q11EdgeS000G025082P05LogP4 q11EdgeS000G025082P05LogP5 q11EdgeS000G025082P05LogP4_exact hBridge19
theorem q11EdgeS000G025082P05LogP6_exact : (q11EdgeS000G025082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P05LogP6 := by
  have hBridge1 : q11EdgeS000G025082P05LogP6 = N3.frac (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801) (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241) := rfl
  have hBridge2 : q11EdgeS000G025082P05LogP5 = N3.frac (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001) (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049) := rfl
  have hBridge3 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hInt4 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge8 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge10 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge9.trans hBridge8
  have hInt11 : (6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58853013286335008165128410090232605887153700017418790242068942496025067323050875326596380058529134698770487289001 : Int) * (35805829617846247777801 : Int) * (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 : Int) = (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801 : Int) * 6036613766052643863051672170436614430899530846948106746898983729989884743086433098581106394983580328597475838233897829115049 * 5703726309703308791539209 := rfl
  have hBridge15 : (q11EdgeS000G025082P05LogP5 * (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801) (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801 : Int) * 34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 = (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801 : Int) * 34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 := rfl
  have hBridge19 : (q11EdgeS000G025082P05LogP5 * (q11EdgeS000G025082P05LogY ^ 2)) = q11EdgeS000G025082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05LogY ^ 2) 5 q11EdgeS000G025082P05LogP5 q11EdgeS000G025082P05LogP6 q11EdgeS000G025082P05LogP5_exact hBridge19
def q11EdgeS000G025082P05LogPositive : QI := ⟨((936721123219 : Rat) / 1099511627776), ((234180280805 : Rat) / 274877906944)⟩
theorem q11EdgeS000G025082P05LogPositive_exact : logPos q11EdgeS000G025082P05LogArgument q11EdgeS000G025082P05LogK = q11EdgeS000G025082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P05LogArgument q11EdgeS000G025082P05LogK q11EdgeS000G025082P05LogDown q11EdgeS000G025082P05LogUp q11EdgeS000G025082P05LogY q11EdgeS000G025082P05LogH0 q11EdgeS000G025082P05LogP6 q11EdgeS000G025082P05LogPositive
    q11EdgeS000G025082P05LogDown_exact q11EdgeS000G025082P05LogUp_exact q11EdgeS000G025082P05LogY_exact q11EdgeS000G025082P05LogH0_exact q11EdgeS000G025082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05LogDown = N3.frac (1288735911677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P05LogUp = N3.frac (644367955839) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082P05LogY = N3.frac (189224283901) (2388247539453) := rfl
  have hBridge7 : q11EdgeS000G025082P05LogH0 = N3.frac (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868) (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865) := rfl
  have hBridge8 : q11EdgeS000G025082P05LogP6 = N3.frac (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801) (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288735911677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288735911676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388247539453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388247539452 rfl
  have hInt15 : (0 : Int) * 2388247539453 ≤ (189224283901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189224283901 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G025082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189224283901 : Int) * (2328977965224402577981004069318201988236881907165352106209976264574028516077503624306485874963170037682630910938316653698117868 : Int) * (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) = (440699187690795658588993805397703736528998404440466913096104853806227460757519288725126927439677275129395019627990276778408957003792843068 : Int) * 2388247539453 * 2324096299930267887274893785618096555896319376075021097556108736046105626088276742953725962068678426510028197720050664209293865 := rfl
  have hBridge21 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0) = N3.frac (440699187690795658588993805397703736528998404440466913096104853806227460757519288725126927439677275129395019627990276778408957003792843068) (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (440699187690795658588993805397703736528998404440466913096104853806227460757519288725126927439677275129395019627990276778408957003792843068 : Int) * (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) = (881398375381591317177987610795407473057996808880933826192209707612454921515038577450253854879354550258790039255980553556817914007585686136 : Int) * 1 * 5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) = N3.frac (881398375381591317177987610795407473057996808880933826192209707612454921515038577450253854879354550258790039255980553556817914007585686136) (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82230211386998203369079997132424291828074856219252206517313894912337618381986162857051092561501870263836429175859569354742774762293481955088382279061770562576173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189224283901 : Int) * (2107280966227352768453345381396343389792008080542024384354458366814376845782013206064542435933470771391999797813483970537856013119266801 : Int) * (82230211386998203369079997132424291828074856219252206517313894912337618381986162857051092561501870263836429175859569354742774762293481955088382279061770562576173 : Int) = (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * 2388247539453 * 34431192758951639413486653854818370915881066964373027323133321790458766850176304724299027748896347001987378153416485966384201775794832526635055456241 := rfl
  have hBridge31 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) = N3.frac (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701) (82230211386998203369079997132424291828074856219252206517313894912337618381986162857051092561501870263836429175859569354742774762293481955088382279061770562576173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388247539453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189224283901 : Int) * (189224283901 : Int) * (5703726309703308791539209 : Int) = (35805829617846247777801 : Int) * 2388247539453 * 2388247539453 := rfl
  have hBridge36 : (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) = N3.frac (35805829617846247777801) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G025082P05LogY ^ 2) = (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogY) := pow_two q11EdgeS000G025082P05LogY
  have hBridge38 : (q11EdgeS000G025082P05LogY ^ 2) = N3.frac (35805829617846247777801) (5703726309703308791539209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5703726309703308791539209 - (35805829617846247777801 : Int) * 1) * (5703726309703308791539209 : Int) = (5667920480085462543761408 : Int) * 1 * 5703726309703308791539209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2)) = N3.frac (5667920480085462543761408) (5703726309703308791539209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82230211386998203369079997132424291828074856219252206517313894912337618381986162857051092561501870263836429175859569354742774762293481955088382279061770562576173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5703726309703308791539209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81714001320369762173580144139433627485769933147807386242250815161285795154712025679169122819866470534953483966869437527971666527971362337156439003169000968421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5667920480085462543761408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * 5703726309703308791539209 * (81714001320369762173580144139433627485769933147807386242250815161285795154712025679169122819866470534953483966869437527971666527971362337156439003169000968421376 : Int) = (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * 82230211386998203369079997132424291828074856219252206517313894912337618381986162857051092561501870263836429175859569354742774762293481955088382279061770562576173 * (5667920480085462543761408 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))) = N3.frac (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701) (81714001320369762173580144139433627485769933147807386242250815161285795154712025679169122819866470534953483966869437527971666527971362337156439003169000968421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81714001320369762173580144139433627485769933147807386242250815161285795154712025679169122819866470534953483966869437527971666527971362337156439003169000968421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * (40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 : Int) = (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * 1 * 81714001320369762173580144139433627485769933147807386242250815161285795154712025679169122819866470534953483966869437527971666527971362337156439003169000968421376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2)))) = N3.frac (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701) (40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G025082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G025082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G025082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G025082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644367955839 : Int) * 1099511627776 - (1288735911677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G025082P05LogUp - q11EdgeS000G025082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288735911677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288735911677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288735911677 : Int) = (1 : Int) * 1099511627776 * (1288735911677 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G025082P05LogUp - q11EdgeS000G025082P05LogDown) / q11EdgeS000G025082P05LogDown) = N3.frac (1) (1288735911677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5243315084723726406138059248946991097003570710317640617211093972849171855760688314413352047608098525992848554540788908044848602211495749967538169370010895473704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((881398375381591317177987610795407473057996808880933826192209707612454921515038577450253854879354550258790039255980553556817914007585686136 : Int) * 40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 - (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * 5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845) * (5243315084723726406138059248946991097003570710317640617211093972849171855760688314413352047608098525992848554540788908044848602211495749967538169370010895473704960 : Int) = (832615983823178125387846543793352613745198490729997981755658524419165728705361571089989001028398698049549043515375621502325933979431969282930171947090276190499953 : Int) * 5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 * 40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) = N3.frac (832615983823178125387846543793352613745198490729997981755658524419165728705361571089989001028398698049549043515375621502325933979431969282930171947090276190499953) (5243315084723726406138059248946991097003570710317640617211093972849171855760688314413352047608098525992848554540788908044848602211495749967538169370010895473704960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G025082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5243315084723726406138059248946991097003570710317640617211093972849171855760688314413352047608098525992848554540788908044848602211495749967538169370010895473704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500041492912647858251386570830058202457768507987751065941914937291066346717900115434012608300027706717762809232787028126225338193082404133561913430214967296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((832615983823178125387846543793352613745198490729997981755658524419165728705361571089989001028398698049549043515375621502325933979431969282930171947090276190499953 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5243315084723726406138059248946991097003570710317640617211093972849171855760688314413352047608098525992848554540788908044848602211495749967538169370010895473704960) * (500041492912647858251386570830058202457768507987751065941914937291066346717900115434012608300027706717762809232787028126225338193082404133561913430214967296000000000000000000000 : Int) = (426006798895536408460657840282450338009818223930366148259319069497321952447256351750439075402665951694270702662895855816884546431706077864947346093962605753996068287153031217057 : Int) * 5243315084723726406138059248946991097003570710317640617211093972849171855760688314413352047608098525992848554540788908044848602211495749967538169370010895473704960 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogK : Rat) * L2.lo)) = N3.frac (426006798895536408460657840282450338009818223930366148259319069497321952447256351750439075402665951694270702662895855816884546431706077864947346093962605753996068287153031217057) (500041492912647858251386570830058202457768507987751065941914937291066346717900115434012608300027706717762809232787028126225338193082404133561913430214967296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((881398375381591317177987610795407473057996808880933826192209707612454921515038577450253854879354550258790039255980553556817914007585686136 : Int) * 40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 + (398748731812578193169494143122548805393287642373370096066352772617168441234656561263688192826737177194165238701593289886967985894340121725388070701 : Int) * 5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845) * (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 : Int) = (2497847951469841412687035316588798351725799834770146776751603068231468277750999932969717688637369134057123718172566371740778028771508873197929157734999377385939629 : Int) * 5550517269760283777263405852924339578368758428890217292973440160471429609468266976728160984348966461912078529234559183320344404900858355845 * 40857000660184881086790072069716813742884966573903693121125407580642897577356012839584561409933235267476741983434718763985833263985681168578219501584500484210688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) = N3.frac (2497847951469841412687035316588798351725799834770146776751603068231468277750999932969717688637369134057123718172566371740778028771508873197929157734999377385939629) (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288735911677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2497847951469841412687035316588798351725799834770146776751603068231468277750999932969717688637369134057123718172566371740778028771508873197929157734999377385939629 : Int) * 1288735911677 + (1 : Int) * 15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880) * (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 : Int) = (2497847951482047129243581174423307498101932967289310806949469474553467420706948877412614205048169387246244731320886733678926489113441595328108111340468871373841069 : Int) * 15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 * 1288735911677 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogUp - q11EdgeS000G025082P05LogDown) / q11EdgeS000G025082P05LogDown)) = N3.frac (2497847951482047129243581174423307498101932967289310806949469474553467420706948877412614205048169387246244731320886733678926489113441595328108111340468871373841069) (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G025082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1500124478737943574754159712490174607373305523963253197825744811873199040153700346302037824900083120153288427698361084378676014579247212400685740290644901888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2497847951482047129243581174423307498101932967289310806949469474553467420706948877412614205048169387246244731320886733678926489113441595328108111340468871373841069 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880) * (1500124478737943574754159712490174607373305523963253197825744811873199040153700346302037824900083120153288427698361084378676014579247212400685740290644901888000000000000000000000 : Int) = (1278020396687802534507470527101301212783264760220183016136972159571041017982723783002209361592581839270971827161888571931962312470812513666429805053760578993349958755131086209309 : Int) * 15729945254171179218414177746840973291010712130952921851633281918547515567282064943240056142824295577978545663622366724134545806634487249902614508110032686421114880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogUp - q11EdgeS000G025082P05LogDown) / q11EdgeS000G025082P05LogDown)) + ((q11EdgeS000G025082P05LogK : Rat) * L2.hi)) = N3.frac (1278020396687802534507470527101301212783264760220183016136972159571041017982723783002209361592581839270971827161888571931962312470812513666429805053760578993349958755131086209309) (1500124478737943574754159712490174607373305523963253197825744811873199040153700346302037824900083120153288427698361084378676014579247212400685740290644901888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (500041492912647858251386570830058202457768507987751065941914937291066346717900115434012608300027706717762809232787028126225338193082404133561913430214967296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936721123219 : Int) * 500041492912647858251386570830058202457768507987751065941914937291066346717900115434012608300027706717762809232787028126225338193082404133561913430214967296000000000000000000000 ≤ (426006798895536408460657840282450338009818223930366148259319069497321952447256351750439075402665951694270702662895855816884546431706077864947346093962605753996068287153031217057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33185814597194532628774177671616448974208165416162793316512576179007835882446595691807611856274894706831598976582129262312594265855152674254760516289613287681542278884446175232 rfl
  have hInt114 : (426006798895536408460657840282450338009818223930366148259319069497321952447256351750439075402665951694270702662895855816884546431706077864947346093962605753996068287153031217057 : Int) * 1099511627776 < ((936721123219 : Int)+1) * 500041492912647858251386570830058202457768507987751065941914937291066346717900115434012608300027706717762809232787028126225338193082404133561913430214967296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466855678315453325622612393158441753483560342571588272625402361112058510835453519742204996443752812010931210256204898863912743927227251459307152913925354008318457721115553824767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogK : Rat) * L2.lo))) = N3.frac (936721123219) 1099511627776 := root129_rdn_cert (936721123219 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1500124478737943574754159712490174607373305523963253197825744811873199040153700346302037824900083120153288427698361084378676014579247212400685740290644901888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936721123220 : Int)-1) * 1500124478737943574754159712490174607373305523963253197825744811873199040153700346302037824900083120153288427698361084378676014579247212400685740290644901888000000000000000000000 < (1278020396687802534507470527101301212783264760220183016136972159571041017982723783002209361592581839270971827161888571931962312470812513666429805053760578993349958755131086209309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1411614702806752009181957594855306357555904292766245732824475297521843707753670999975927066871763378121768110611716197901342903241468710213229384755030892604643190256324034166783 rfl
  have hInt118 : (1278020396687802534507470527101301212783264760220183016136972159571041017982723783002209361592581839270971827161888571931962312470812513666429805053760578993349958755131086209309 : Int) * 1099511627776 ≤ (936721123220 : Int) * 1500124478737943574754159712490174607373305523963253197825744811873199040153700346302037824900083120153288427698361084378676014579247212400685740290644901888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88509775931191565572202117634868249817401231197007465001269514351355332400029346326110758028319742031520317086644886477333111337778502187456355535614009283356809743675965833216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogUp - q11EdgeS000G025082P05LogDown) / q11EdgeS000G025082P05LogDown)) + ((q11EdgeS000G025082P05LogK : Rat) * L2.hi))) = N3.frac (936721123220) 1099511627776 := root129_rup_cert (936721123220 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G025082P05LogPositive.lo = N3.frac (936721123219) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G025082P05LogPositive.hi = N3.frac (234180280805) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936721123219 : Int) * 1099511627776 = (936721123219 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogK : Rat) * L2.lo))) = q11EdgeS000G025082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936721123220 : Int) * 274877906944 = (234180280805 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P05LogY * q11EdgeS000G025082P05LogP6) / ((1 : Rat) - (q11EdgeS000G025082P05LogY ^ 2))))) + ((q11EdgeS000G025082P05LogUp - q11EdgeS000G025082P05LogDown) / q11EdgeS000G025082P05LogDown)) + ((q11EdgeS000G025082P05LogK : Rat) * L2.hi))) = q11EdgeS000G025082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G025082P05LogValue : QI := ⟨((936721123219 : Rat) / 1099511627776), ((234180280805 : Rat) / 274877906944)⟩
theorem q11EdgeS000G025082P05LogValue_exact : logI q11EdgeS000G025082P05LogArgument = q11EdgeS000G025082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P05LogArgument q11EdgeS000G025082P05LogK q11EdgeS000G025082P05LogPositive q11EdgeS000G025082P05LogValue q11EdgeS000G025082P05LogK_exact q11EdgeS000G025082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05LogArgument = N3.frac (14662444983698090653155553859364030064226969) (6254783701269791932062282014274262506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6254783701269791932062282014274262506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254783701269791932062282014274262506249999 rfl
  have hInt7 : (0 : Int) * 6254783701269791932062282014274262506250000 < (14662444983698090653155553859364030064226969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14662444983698090653155553859364030064226968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P05LogPositive.lo = N3.frac (936721123219) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082P05LogPositive.hi = N3.frac (234180280805) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G025082P05LogValue.lo = N3.frac (936721123219) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082P05LogValue.hi = N3.frac (234180280805) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936721123219 : Int) * 1099511627776 = (936721123219 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082P05LogPositive.lo = q11EdgeS000G025082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234180280805 : Int) * 274877906944 = (234180280805 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G025082P05LogPositive.hi = q11EdgeS000G025082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P05AtanMagnitude : Rat := ((294424564423354362649 : Rat) / 8614252925000000000)
def q11EdgeS000G025082P05AtanReduced : Rat := ((8614252925000000000 : Rat) / 294424564423354362649)
def q11EdgeS000G025082P05AtanRatio : Rat := ((8614252925000000000 : Rat) / 294424564423354362649)
def q11EdgeS000G025082P05AtanDown : Rat := ((32169432853 : Rat) / 1099511627776)
def q11EdgeS000G025082P05AtanUp : Rat := ((16084716427 : Rat) / 549755813888)
def q11EdgeS000G025082P05AtanIndex : Nat := 0
theorem q11EdgeS000G025082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P05AtanArgument = q11EdgeS000G025082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P05AtanArgument = N3.frac (294424564423354362649) (8614252925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8614252925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8614252924999999999 rfl
  have hInt5 : (0 : Int) * 8614252925000000000 ≤ (294424564423354362649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294424564423354362649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P05AtanMagnitude = N3.frac (294424564423354362649) (8614252925000000000) := rfl
  have hInt8 : (8614252925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8614252925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (294424564423354362649 : Int) * 8614252925000000000 = (294424564423354362649 : Int) * 8614252925000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P05AtanArgument = q11EdgeS000G025082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P05AtanMagnitude = q11EdgeS000G025082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P05AtanMagnitude = N3.frac (294424564423354362649) (8614252925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8614252925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8614252924999999999 rfl
  have hInt5 : (1 : Int) * 8614252925000000000 < (294424564423354362649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285810311498354362648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8614252925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8614252925000000000 * (294424564423354362649 : Int) = (8614252925000000000 : Int) * 1 * (294424564423354362649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P05AtanMagnitude) = N3.frac (8614252925000000000) (294424564423354362649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P05AtanReduced = N3.frac (8614252925000000000) (294424564423354362649) := rfl
  have hInt14 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8614252925000000000 : Int) * 294424564423354362649 = (8614252925000000000 : Int) * 294424564423354362649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P05AtanMagnitude) = q11EdgeS000G025082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P05AtanIndex_exact : atIdx q11EdgeS000G025082P05AtanReduced = q11EdgeS000G025082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P05AtanReduced = N3.frac (8614252925000000000) (294424564423354362649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (294424564423354362649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294424564423354362648 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8614252925000000000 : Int) * 8 < (1 : Int) * 294424564423354362649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225510541023354362648 rfl
  have hBridge13 : q11EdgeS000G025082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P05AtanIndex]
theorem q11EdgeS000G025082P05AtanRatio_exact : (q11EdgeS000G025082P05AtanReduced - (q11EdgeS000G025082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P05AtanReduced * ((q11EdgeS000G025082P05AtanIndex : Rat) / 4)) = q11EdgeS000G025082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P05AtanReduced = N3.frac (8614252925000000000) (294424564423354362649) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8614252925000000000 : Int) * 1 - (0 : Int) * 294424564423354362649) * (294424564423354362649 : Int) = (8614252925000000000 : Int) * 294424564423354362649 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P05AtanReduced - ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (8614252925000000000) (294424564423354362649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8614252925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 294424564423354362649 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P05AtanReduced * ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P05AtanReduced * ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8614252925000000000 : Int) * 1 * (294424564423354362649 : Int) = (8614252925000000000 : Int) * 294424564423354362649 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P05AtanReduced - ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P05AtanReduced * ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8614252925000000000) (294424564423354362649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P05AtanRatio = N3.frac (8614252925000000000) (294424564423354362649) := rfl
  have hInt35 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (294424564423354362649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8614252925000000000 : Int) * 294424564423354362649 = (8614252925000000000 : Int) * 294424564423354362649 := rfl
  have hBridge38 : ((q11EdgeS000G025082P05AtanReduced - ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P05AtanReduced * ((q11EdgeS000G025082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P05AtanDown_exact : rdn q11EdgeS000G025082P05AtanRatio = q11EdgeS000G025082P05AtanDown := by
  have hBridge1 : q11EdgeS000G025082P05AtanRatio = N3.frac (8614252925000000000) (294424564423354362649) := rfl
  have hInt2 : 0 < (294424564423354362649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32169432853 : Int) * 294424564423354362649 ≤ (8614252925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150048410538383292403 rfl
  have hInt4 : (8614252925000000000 : Int) * 1099511627776 < ((32169432853 : Int)+1) * 294424564423354362649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144376153884971070245 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P05AtanRatio) = N3.frac (32169432853) 1099511627776 := root129_rdn_cert (32169432853 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32169432853 : Int) * 1099511627776 = (32169432853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P05AtanRatio) = q11EdgeS000G025082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P05AtanUp_exact : rup q11EdgeS000G025082P05AtanRatio = q11EdgeS000G025082P05AtanUp := by
  have hBridge1 : q11EdgeS000G025082P05AtanRatio = N3.frac (8614252925000000000) (294424564423354362649) := rfl
  have hInt2 : 0 < (294424564423354362649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32169432854 : Int)-1) * 294424564423354362649 < (8614252925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150048410538383292402 rfl
  have hInt4 : (8614252925000000000 : Int) * 1099511627776 ≤ (32169432854 : Int) * 294424564423354362649 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144376153884971070246 rfl
  have hBridge5 : (rup q11EdgeS000G025082P05AtanRatio) = N3.frac (32169432854) 1099511627776 := root129_rup_cert (32169432854 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P05AtanUp = N3.frac (16084716427) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32169432854 : Int) * 549755813888 = (16084716427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P05AtanRatio) = q11EdgeS000G025082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P05AtanH0 : Rat := ((8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G025082P05AtanH1 : Rat := ((2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G025082P05AtanH2 : Rat := ((1223676842484260912697482683166385765131103669105887421166305460213035009613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G025082P05AtanH3 : Rat := ((144592396100101526481734506058611382517767391266959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G025082P05AtanH4 : Rat := ((13288870164070167840291455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P05AtanP1 : Rat := ((1034872410083675719609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082P05AtanP2 : Rat := ((1070960905152395487227501801432083987112881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082P05AtanP3 : Rat := ((1108307893020454359551981695731287588596089556875406199988183529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082P05AtanP4 : Rat := ((1146957260364838242861386924828977590445835288771391819625673007516726314085836120161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082P05AtanP5 : Rat := ((1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082P05AtanP6 : Rat := ((1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082P05AtanH6_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 6 0 = q11EdgeS000G025082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P05AtanH5_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 5 1 = q11EdgeS000G025082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1034872410083675719609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH6)) = q11EdgeS000G025082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P05AtanDown ^ 2) 5 0 q11EdgeS000G025082P05AtanH6 q11EdgeS000G025082P05AtanH5 q11EdgeS000G025082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19599e6ad1a230e7 : q11EdgeS000G025082P05AtanH4 = N3.frac (13288870164070167840291455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanH4_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 4 2 = q11EdgeS000G025082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH4 = N3.frac (13288870164070167840291455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19599e6ad1a230e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1034872410083675719609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1034872410083675719609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH5) = N3.frac (-1034872410083675719609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1034872410083675719609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288870164070167840291455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH5)) = N3.frac (13288870164070167840291455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288870164070167840291455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288870164070167840291455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH5)) = q11EdgeS000G025082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P05AtanDown ^ 2) 4 1 q11EdgeS000G025082P05AtanH5 q11EdgeS000G025082P05AtanH4 q11EdgeS000G025082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7aa8da28aa35ef5f : q11EdgeS000G025082P05AtanH3 = N3.frac (144592396100101526481734506058611382517767391266959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanH3_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 3 3 = q11EdgeS000G025082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH3 = N3.frac (144592396100101526481734506058611382517767391266959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7aa8da28aa35ef5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P05AtanH4 = N3.frac (13288870164070167840291455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19599e6ad1a230e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1034872410083675719609 : Int) * (13288870164070167840291455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13752285093980345775756054328662346881418641095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH4) = N3.frac (-13752285093980345775756054328662346881418641095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13752285093980345775756054328662346881418641095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144592396100101526481734506058611382517767391266959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH4)) = N3.frac (144592396100101526481734506058611382517767391266959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144592396100101526481734506058611382517767391266959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144592396100101526481734506058611382517767391266959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH4)) = q11EdgeS000G025082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P05AtanDown ^ 2) 3 2 q11EdgeS000G025082P05AtanH4 q11EdgeS000G025082P05AtanH3 q11EdgeS000G025082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ea37c95e974fd564 : q11EdgeS000G025082P05AtanH2 = N3.frac (1223676842484260912697482683166385765131103669105887421166305460213035009613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanH2_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 2 4 = q11EdgeS000G025082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH2 = N3.frac (1223676842484260912697482683166385765131103669105887421166305460213035009613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea37c95e974fd564
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P05AtanH3 = N3.frac (144592396100101526481734506058611382517767391266959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7aa8da28aa35ef5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1034872410083675719609 : Int) * (144592396100101526481734506058611382517767391266959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-149634681431885540748496969691353267468534285783303362393527456550099031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH3) = N3.frac (-149634681431885540748496969691353267468534285783303362393527456550099031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-149634681431885540748496969691353267468534285783303362393527456550099031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223676842484260912697482683166385765131103669105887421166305460213035009613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH3)) = N3.frac (1223676842484260912697482683166385765131103669105887421166305460213035009613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223676842484260912697482683166385765131103669105887421166305460213035009613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223676842484260912697482683166385765131103669105887421166305460213035009613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH3)) = q11EdgeS000G025082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P05AtanDown ^ 2) 2 3 q11EdgeS000G025082P05AtanH3 q11EdgeS000G025082P05AtanH2 q11EdgeS000G025082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f71a8f7a80c1eb5f : q11EdgeS000G025082P05AtanH1 = N3.frac (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanH1_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 1 5 = q11EdgeS000G025082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH1 = N3.frac (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f71a8f7a80c1eb5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P05AtanH2 = N3.frac (1223676842484260912697482683166385765131103669105887421166305460213035009613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ea37c95e974fd564
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1034872410083675719609 : Int) * (1223676842484260912697482683166385765131103669105887421166305460213035009613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1266349403145269518155782980388137056587682699584491420471874893991454521259810100201278007601317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH2) = N3.frac (-1266349403145269518155782980388137056587682699584491420471874893991454521259810100201278007601317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1266349403145269518155782980388137056587682699584491420471874893991454521259810100201278007601317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH2)) = N3.frac (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH2)) = q11EdgeS000G025082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P05AtanDown ^ 2) 1 4 q11EdgeS000G025082P05AtanH2 q11EdgeS000G025082P05AtanH1 q11EdgeS000G025082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_858dc74907797c9f : q11EdgeS000G025082P05AtanH0 = N3.frac (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanH0_exact : hsum (-q11EdgeS000G025082P05AtanDown ^ 2) 0 6 = q11EdgeS000G025082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge8 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (-1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P05AtanH0 = N3.frac (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_858dc74907797c9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P05AtanH1 = N3.frac (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f71a8f7a80c1eb5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1034872410083675719609 : Int) * (2465798677085505875648094287645444555309536040622349457868361182140672328755380025176319932404143963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2551787019736616720317153570331526391242772669756945113265420146407772680988535103295759130315006664427087813517658070467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH1) = N3.frac (-2551787019736616720317153570331526391242772669756945113265420146407772680988535103295759130315006664427087813517658070467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2551787019736616720317153570331526391242772669756945113265420146407772680988535103295759130315006664427087813517658070467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH1)) = N3.frac (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P05AtanDown ^ 2)) * q11EdgeS000G025082P05AtanH1)) = q11EdgeS000G025082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P05AtanDown ^ 2) 0 5 q11EdgeS000G025082P05AtanH1 q11EdgeS000G025082P05AtanH0 q11EdgeS000G025082P05AtanH1_exact hBridge33
theorem q11EdgeS000G025082P05AtanP0_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3883701cea7f712e : q11EdgeS000G025082P05AtanP1 = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanP1_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP1 = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3883701cea7f712e
  have hBridge2 : q11EdgeS000G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge10 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1034872410083675719609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05AtanP0 * (q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034872410083675719609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1034872410083675719609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P05AtanP0 * (q11EdgeS000G025082P05AtanDown ^ 2)) = q11EdgeS000G025082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05AtanDown ^ 2) 0 q11EdgeS000G025082P05AtanP0 q11EdgeS000G025082P05AtanP1 q11EdgeS000G025082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9cd67e33ccf80fa0 : q11EdgeS000G025082P05AtanP2 = N3.frac (1070960905152395487227501801432083987112881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanP2_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP2 = N3.frac (1070960905152395487227501801432083987112881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9cd67e33ccf80fa0
  have hBridge2 : q11EdgeS000G025082P05AtanP1 = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3883701cea7f712e
  have hBridge3 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge10 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034872410083675719609 : Int) * (1034872410083675719609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1070960905152395487227501801432083987112881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05AtanP1 * (q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (1070960905152395487227501801432083987112881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1070960905152395487227501801432083987112881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1070960905152395487227501801432083987112881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P05AtanP1 * (q11EdgeS000G025082P05AtanDown ^ 2)) = q11EdgeS000G025082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05AtanDown ^ 2) 1 q11EdgeS000G025082P05AtanP1 q11EdgeS000G025082P05AtanP2 q11EdgeS000G025082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_234b9412db25370e : q11EdgeS000G025082P05AtanP3 = N3.frac (1108307893020454359551981695731287588596089556875406199988183529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanP3_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP3 = N3.frac (1108307893020454359551981695731287588596089556875406199988183529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_234b9412db25370e
  have hBridge2 : q11EdgeS000G025082P05AtanP2 = N3.frac (1070960905152395487227501801432083987112881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9cd67e33ccf80fa0
  have hBridge3 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge10 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1070960905152395487227501801432083987112881 : Int) * (1034872410083675719609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1108307893020454359551981695731287588596089556875406199988183529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05AtanP2 * (q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (1108307893020454359551981695731287588596089556875406199988183529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1108307893020454359551981695731287588596089556875406199988183529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1108307893020454359551981695731287588596089556875406199988183529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P05AtanP2 * (q11EdgeS000G025082P05AtanDown ^ 2)) = q11EdgeS000G025082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05AtanDown ^ 2) 2 q11EdgeS000G025082P05AtanP2 q11EdgeS000G025082P05AtanP3 q11EdgeS000G025082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8280749e421af8bf : q11EdgeS000G025082P05AtanP4 = N3.frac (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanP4_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP4 = N3.frac (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8280749e421af8bf
  have hBridge2 : q11EdgeS000G025082P05AtanP3 = N3.frac (1108307893020454359551981695731287588596089556875406199988183529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_234b9412db25370e
  have hBridge3 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge10 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1108307893020454359551981695731287588596089556875406199988183529 : Int) * (1034872410083675719609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05AtanP3 * (q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P05AtanP3 * (q11EdgeS000G025082P05AtanDown ^ 2)) = q11EdgeS000G025082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05AtanDown ^ 2) 3 q11EdgeS000G025082P05AtanP3 q11EdgeS000G025082P05AtanP4 q11EdgeS000G025082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_82dca6a75cf1b716 : q11EdgeS000G025082P05AtanP5 = N3.frac (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanP5_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP5 = N3.frac (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82dca6a75cf1b716
  have hBridge2 : q11EdgeS000G025082P05AtanP4 = N3.frac (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8280749e421af8bf
  have hBridge3 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge10 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1146957260364838242861386924828977590445835288771391819625673007516726314085836120161 : Int) * (1034872410083675719609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05AtanP4 * (q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P05AtanP4 * (q11EdgeS000G025082P05AtanDown ^ 2)) = q11EdgeS000G025082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05AtanDown ^ 2) 4 q11EdgeS000G025082P05AtanP4 q11EdgeS000G025082P05AtanP5 q11EdgeS000G025082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_200cfe13e242ba66 : q11EdgeS000G025082P05AtanP6 = N3.frac (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanP6_exact : (q11EdgeS000G025082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P05AtanP6 = N3.frac (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_200cfe13e242ba66
  have hBridge2 : q11EdgeS000G025082P05AtanP5 = N3.frac (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82dca6a75cf1b716
  have hBridge3 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32169432853 : Int) * (32169432853 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1034872410083675719609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P05AtanDown ^ 2) = (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanDown) := pow_two q11EdgeS000G025082P05AtanDown
  have hBridge10 : (q11EdgeS000G025082P05AtanDown ^ 2) = N3.frac (1034872410083675719609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1186954424296730105771923796692562535035522828890186342355338051160456793883315512971102148358916267937049 : Int) * (1034872410083675719609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P05AtanP5 * (q11EdgeS000G025082P05AtanDown ^ 2)) = N3.frac (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P05AtanP5 * (q11EdgeS000G025082P05AtanDown ^ 2)) = q11EdgeS000G025082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P05AtanDown ^ 2) 5 q11EdgeS000G025082P05AtanP5 q11EdgeS000G025082P05AtanP6 q11EdgeS000G025082P05AtanP5_exact hBridge19
def q11EdgeS000G025082P05AtanSeries : QI := ⟨((4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Rat) / (45045 * 2 ^ 520)), ((4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P05AtanShifted : QI := ⟨((4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Rat) / (45045 * 2 ^ 520)), ((4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P05AtanPositive : QI := ⟨((4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G025082P05AtanValue : QI := ⟨((1694948567907 : Rat) / 1099511627776), ((1694948567909 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0f52a322aaafca17 : q11EdgeS000G025082P05AtanSeries.lo = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08c0636677214fa9 : q11EdgeS000G025082P05AtanSeries.hi = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanSeries_exact : atser q11EdgeS000G025082P05AtanRatio = q11EdgeS000G025082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P05AtanRatio q11EdgeS000G025082P05AtanDown q11EdgeS000G025082P05AtanUp q11EdgeS000G025082P05AtanH0 q11EdgeS000G025082P05AtanP6 q11EdgeS000G025082P05AtanSeries
    q11EdgeS000G025082P05AtanDown_exact q11EdgeS000G025082P05AtanUp_exact q11EdgeS000G025082P05AtanH0_exact q11EdgeS000G025082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05AtanDown = N3.frac (32169432853) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P05AtanUp = N3.frac (16084716427) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082P05AtanH0 = N3.frac (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_858dc74907797c9f
  have hBridge7 : q11EdgeS000G025082P05AtanP6 = N3.frac (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_200cfe13e242ba66
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (32169432853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32169432853 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32169432853 : Int) * (8944944040551401646437442777420104618161187799483502526844969250266936237607366204288425389985362579260977403072052406477373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (287753776686360824360102962093245880086171535246207362618595068237311957621742620487037981228234460146394902931276705811070912987335169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanH0) = N3.frac (287753776686360824360102962093245880086171535246207362618595068237311957621742620487037981228234460146394902931276705811070912987335169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32169432853 : Int) * (1228346385731438905275860895165702627824482529800935412547287482403811766400210863452130155755019169073997824049099228986893841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) = N3.frac (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) / (13 : Rat)) = N3.frac (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((287753776686360824360102962093245880086171535246207362618595068237311957621742620487037981228234460146394902931276705811070912987335169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanH0) - ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) / (13 : Rat))) = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((287753776686360824360102962093245880086171535246207362618595068237311957621742620487037981228234460146394902931276705811070912987335169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (39515206576012761154343634508801542994365340211902763210529818352476841650462904896864452825377520677253827189015606222027952635088758373 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4522348614260928516167806187753423354215346216259655786846638905219382082331527966636860514073163119364071668996258722026624543560191917099812704514325029711117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanH0) + ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) / (13 : Rat))) = N3.frac (4522348614260928516167806187753423354215346216259655786846638905219382082331527966636860514073163119364071668996258722026624543560191917099812704514325029711117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16084716427 : Int) * 1099511627776 - (32169432853 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082P05AtanUp - q11EdgeS000G025082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4522348614260928516167806187753423354215346216259655786846638905219382082331527966636860514073163119364071668996258722026624543560191917099812704514325029711117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanH0) + ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P05AtanUp - q11EdgeS000G025082P05AtanDown)) = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P05AtanSeries.lo = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f52a322aaafca17
  have hBridge52 : q11EdgeS000G025082P05AtanSeries.hi = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08c0636677214fa9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanH0) - ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) / (13 : Rat))) = q11EdgeS000G025082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanH0) + ((q11EdgeS000G025082P05AtanDown * q11EdgeS000G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P05AtanUp - q11EdgeS000G025082P05AtanDown)) = q11EdgeS000G025082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_efec04bb6f271cad : q11EdgeS000G025082P05AtanShifted.lo = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43e6d8d0a44dc768 : q11EdgeS000G025082P05AtanShifted.hi = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanShifted_exact : atanS q11EdgeS000G025082P05AtanReduced = q11EdgeS000G025082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P05AtanReduced q11EdgeS000G025082P05AtanRatio q11EdgeS000G025082P05AtanIndex q11EdgeS000G025082P05AtanSeries q11EdgeS000G025082P05AtanShifted
    q11EdgeS000G025082P05AtanIndex_exact q11EdgeS000G025082P05AtanRatio_exact q11EdgeS000G025082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05AtanSeries.lo = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f52a322aaafca17
  have hBridge5 : q11EdgeS000G025082P05AtanSeries.hi = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08c0636677214fa9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P05AtanSeries.lo) = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P05AtanSeries.hi) = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P05AtanShifted.lo = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efec04bb6f271cad
  have hBridge17 : q11EdgeS000G025082P05AtanShifted.hi = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43e6d8d0a44dc768
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P05AtanSeries.lo) = q11EdgeS000G025082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P05AtanSeries.hi) = q11EdgeS000G025082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b8495336142421a7 : q11EdgeS000G025082P05AtanPositive.lo = N3.frac (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8de78e34cd9f1de : q11EdgeS000G025082P05AtanPositive.hi = N3.frac (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P05AtanPositive_exact : atanP q11EdgeS000G025082P05AtanMagnitude = q11EdgeS000G025082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P05AtanMagnitude q11EdgeS000G025082P05AtanReduced q11EdgeS000G025082P05AtanShifted q11EdgeS000G025082P05AtanPositive
    q11EdgeS000G025082P05AtanReduced_exact q11EdgeS000G025082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05AtanMagnitude = N3.frac (294424564423354362649) (8614252925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8614252925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8614252924999999999 rfl
  have hInt7 : (1 : Int) * 8614252925000000000 < (294424564423354362649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285810311498354362648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P05AtanShifted.lo = N3.frac (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efec04bb6f271cad
  have hBridge24 : q11EdgeS000G025082P05AtanShifted.hi = N3.frac (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43e6d8d0a44dc768
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4522348614401547679616790057816007401431379392502101390182982530709832807577852836611996856431482307776566664837153126138988304888517371164286245325946870689037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P05AtanShifted.hi) = N3.frac (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4522348614260928515893965806181654919415744829113661093895687097550895933282556325454196001435455188428801010916392503733255521140313765981158992753159934186227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P05AtanShifted.lo) = N3.frac (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P05AtanPositive.lo = N3.frac (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8495336142421a7
  have hBridge46 : q11EdgeS000G025082P05AtanPositive.hi = N3.frac (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8de78e34cd9f1de
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P05AtanShifted.hi) = q11EdgeS000G025082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P05AtanShifted.lo) = q11EdgeS000G025082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P05AtanValue_exact : atanI q11EdgeS000G025082P05AtanArgument = q11EdgeS000G025082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P05AtanArgument q11EdgeS000G025082P05AtanMagnitude q11EdgeS000G025082P05AtanPositive q11EdgeS000G025082P05AtanValue
    q11EdgeS000G025082P05AtanMagnitude_exact q11EdgeS000G025082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05AtanArgument = N3.frac (294424564423354362649) (8614252925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8614252925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8614252924999999999 rfl
  have hInt7 : (0 : Int) * 8614252925000000000 ≤ (294424564423354362649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294424564423354362649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P05AtanPositive.lo = N3.frac (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8495336142421a7
  have hBridge10 : q11EdgeS000G025082P05AtanPositive.hi = N3.frac (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8de78e34cd9f1de
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694948567907 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1778871265335216310748358655707011680379130353111271867688389209764096889418890050067476022463892110746712245845945586351238828937673444806196637718521984960112748749737951232 rfl
  have hInt13 : (4546017641224296428848582562666127645917911339388136612576568791942993721830099570546059018053476114024131197550546549551086746090136013900217174582224551506289509428606936807 : Int) * 1099511627776 < ((1694948567907 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1170126333318417899946523942164972395852842466168925201157107983753710047762081256426862003712514944430521567884573281620964997484514705795547032786746853439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P05AtanPositive.lo) = N3.frac (1694948567907) 1099511627776 := root129_rdn_cert (1694948567907 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694948567909 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1778871287290351099704194306571604729236305202848857256756986633309469423377980435847194339713234438525769332935154900969117770351535441637284920179974203065878453218101428223 rfl
  have hInt17 : (4546017641226978526560067209999955823723698118164782152622632209680884439426358316263209378861589129418674223548752662860529524956232066896067406753214637624113176816777812249 : Int) * 1099511627776 ≤ (1694948567909 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1170126311363283110990688291300379346995667616431339812088510560208337513802990870647143686463172616651464480795363967003086056070652708964458750325294635334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G025082P05AtanPositive.hi) = N3.frac (1694948567909) 1099511627776 := root129_rup_cert (1694948567909 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P05AtanValue.lo = N3.frac (1694948567907) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082P05AtanValue.hi = N3.frac (1694948567909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694948567907 : Int) * 1099511627776 = (1694948567907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P05AtanPositive.lo) = q11EdgeS000G025082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694948567909 : Int) * 1099511627776 = (1694948567909 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P05AtanPositive.hi) = q11EdgeS000G025082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P05 : EV := ⟨⟨((-890032895861 : Rat) / 1099511627776), ((-890032895859 : Rat) / 1099511627776)⟩, ⟨((936721123219 : Rat) / 2199023255552), ((234180280805 : Rat) / 549755813888)⟩, ⟨((1694948567907 : Rat) / 1099511627776), ((1694948567909 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082P05AtU_exact : edge q11EdgeS000G025082P05U q11EdgeS000G025082Y = q11EdgeS000G025082P05 := by
  refine q11Edge082_exact q11EdgeS000G025082P05U q11EdgeS000G025082Y q11EdgeS000G025082P05LogArgument q11EdgeS000G025082P05AtanArgument q11EdgeS000G025082P05LogValue q11EdgeS000G025082P05AtanValue q11EdgeS000G025082P05
    q11EdgeS000G025082P05LogArgument_exact q11EdgeS000G025082P05AtanArgument_exact q11EdgeS000G025082P05LogValue_exact q11EdgeS000G025082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P05U = N3.frac (3827519337503606714437) (2500956557253602502500) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (2500956557253602502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500956557253602502499 rfl
  have hInt18 : (0 : Int) * 2500956557253602502500 ≤ (3827519337503606714437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827519337503606714437 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P05LogValue.lo = N3.frac (936721123219) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082P05LogValue.hi = N3.frac (234180280805) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936721123219 : Int) * (2199023255552 : Int) = (936721123219 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) = N3.frac (936721123219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (234180280805 : Int) * (549755813888 : Int) = (234180280805 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) = N3.frac (234180280805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P05AtanValue.lo = N3.frac (1694948567907) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082P05AtanValue.hi = N3.frac (1694948567909) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936721123219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262302132333 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262302132333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827519337503606714437 : Int) * (-1262302132333 : Int) * (5499661630525938855127684218880000 : Int) = (-4831485821276594252712041315591521 : Int) * 2500956557253602502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4831485821276594252712041315591521) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1694948567907 : Int) * (8593221297696779461137006592 : Int) = (593154073639458332542734375 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.lo) = N3.frac (593154073639458332542734375) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4831485821276594252712041315591521 : Int) * 8593221297696779461137006592 + (593154073639458332542734375 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-4451867214147340919884691315591521 : Int) * 5499661630525938855127684218880000 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.lo)) = N3.frac (-4451867214147340919884691315591521) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((234180280805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315575533083 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315575533083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827519337503606714437 : Int) * (-315575533083 : Int) * (1374915407631484713781921054720000 : Int) = (-1207871455318191683343634427219271 : Int) * 2500956557253602502500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1207871455318191683343634427219271) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1694948567909 : Int) * (8593221297696779461137006592 : Int) = (593154073640158240592890625 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.hi) = N3.frac (593154073640158240592890625) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1207871455318191683343634427219271 : Int) * 8593221297696779461137006592 + (593154073640158240592890625 : Int) * 1374915407631484713781921054720000) * (1374915407631484713781921054720000 : Int) = (-1112966803535766364848771927219271 : Int) * 1374915407631484713781921054720000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.hi)) = N3.frac (-1112966803535766364848771927219271) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-890032895861 : Int) * 5499661630525938855127684218880000 ≤ (-4451867214147340919884691315591521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2881204980681579611191987041992704 rfl
  have hInt80 : (-4451867214147340919884691315591521 : Int) * 1099511627776 < ((-890032895861 : Int)+1) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2618456649844359243935697176887295 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.lo))) = N3.frac (-890032895861) 1099511627776 := root129_rdn_cert (-890032895861 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374915407631484713781921054720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-890032895859 : Int)-1) * 1374915407631484713781921054720000 < (-1112966803535766364848771927219271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520615468142919074913862973128703 rfl
  have hInt84 : (-1112966803535766364848771927219271 : Int) * 1099511627776 ≤ (-890032895859 : Int) * 1374915407631484713781921054720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 854299939488565638868058081591296 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.hi))) = N3.frac (-890032895859) 1099511627776 := root129_rup_cert (-890032895859 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P05.g.lo = N3.frac (-890032895861) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-890032895861 : Int) * 1099511627776 = (-890032895861 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.lo))) = q11EdgeS000G025082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P05.g.hi = N3.frac (-890032895859) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-890032895859 : Int) * 1099511627776 = (-890032895859 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P05AtanValue.hi))) = q11EdgeS000G025082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P05.l.lo = N3.frac (936721123219) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936721123219 : Int) * 2199023255552 = (936721123219 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.lo) = q11EdgeS000G025082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P05.l.hi = N3.frac (234180280805) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (234180280805 : Int) * 549755813888 = (234180280805 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P05LogValue.hi) = q11EdgeS000G025082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P05.a.lo = N3.frac (1694948567907) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694948567907 : Int) * 1099511627776 = (1694948567907 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082P05AtanValue.lo = q11EdgeS000G025082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P05.a.hi = N3.frac (1694948567909) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694948567909 : Int) * 1099511627776 = (1694948567909 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082P05AtanValue.hi = q11EdgeS000G025082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P05_exact : edge (q11EdgeS000G025082X - pinnedEdge 5) q11EdgeS000G025082Y = q11EdgeS000G025082P05 := by
  rw [q11EdgeS000G025082P05U_exact]
  exact q11EdgeS000G025082P05AtU_exact

end Li2Lean.P0.Q11Data
end
