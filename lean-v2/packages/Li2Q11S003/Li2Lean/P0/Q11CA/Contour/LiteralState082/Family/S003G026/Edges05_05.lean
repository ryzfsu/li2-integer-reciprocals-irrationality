/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P05U : Rat := ((234970202916339329317 : Rat) / 160455079090578102500)
def q11EdgeS003G026082P05LogArgument : Rat := ((58656598642748902478786853021129375686489 : Rat) / 25745832405963674192819587652500506250000)
def q11EdgeS003G026082P05AtanArgument : Rat := ((234970202916339329317 : Rat) / 58699253693750000000)
theorem q11EdgeS003G026082P05U_exact : q11EdgeS003G026082X - pinnedEdge 5 = q11EdgeS003G026082P05U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (28 : Int) * 320910158181156205000) * (160455079090578102500 : Int) = (234970202916339329317 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 5) = N3.frac (234970202916339329317) (160455079090578102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P05U = N3.frac (234970202916339329317) (160455079090578102500) := rfl
  have hInt9 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (234970202916339329317 : Int) * 160455079090578102500 = (234970202916339329317 : Int) * 160455079090578102500 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 5) = q11EdgeS003G026082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P05LogArgument_exact : q11EdgeS003G026082P05U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P05LogArgument := by
  have hBridge1 : q11EdgeS003G026082P05U = N3.frac (234970202916339329317) (160455079090578102500) := rfl
  have hInt2 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234970202916339329317 : Int) * (234970202916339329317 : Int) * (25745832405963674192819587652500506250000 : Int) = (55210996258545679459997790521129375686489 : Int) * 160455079090578102500 * 160455079090578102500 := rfl
  have hBridge6 : (q11EdgeS003G026082P05U * q11EdgeS003G026082P05U) = N3.frac (55210996258545679459997790521129375686489) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05U ^ 2) = (q11EdgeS003G026082P05U * q11EdgeS003G026082P05U) := pow_two q11EdgeS003G026082P05U
  have hBridge8 : (q11EdgeS003G026082P05U ^ 2) = N3.frac (55210996258545679459997790521129375686489) (25745832405963674192819587652500506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((55210996258545679459997790521129375686489 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 25745832405963674192819587652500506250000) * (25745832405963674192819587652500506250000 : Int) = (58656598642748902478786853021129375686489 : Int) * 25745832405963674192819587652500506250000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P05U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (58656598642748902478786853021129375686489) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P05LogArgument = N3.frac (58656598642748902478786853021129375686489) (25745832405963674192819587652500506250000) := rfl
  have hInt23 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58656598642748902478786853021129375686489 : Int) * 25745832405963674192819587652500506250000 = (58656598642748902478786853021129375686489 : Int) * 25745832405963674192819587652500506250000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P05U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P05AtanArgument_exact : q11EdgeS003G026082P05U / q11EdgeS003G026082Y = q11EdgeS003G026082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P05U = N3.frac (234970202916339329317) (160455079090578102500) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (234970202916339329317 : Int) * 64182031636231241 * (58699253693750000000 : Int) = (234970202916339329317 : Int) * 160455079090578102500 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P05U / q11EdgeS003G026082Y) = N3.frac (234970202916339329317) (58699253693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P05AtanArgument = N3.frac (234970202916339329317) (58699253693750000000) := rfl
  have hInt10 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (234970202916339329317 : Int) * 58699253693750000000 = (234970202916339329317 : Int) * 58699253693750000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P05U / q11EdgeS003G026082Y) = q11EdgeS003G026082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P05LogK : Int := 1
def q11EdgeS003G026082P05LogDown : Rat := ((1252505866513 : Rat) / 1099511627776)
def q11EdgeS003G026082P05LogUp : Rat := ((626252933257 : Rat) / 549755813888)
def q11EdgeS003G026082P05LogY : Rat := ((152994238737 : Rat) / 2352017494289)
theorem q11EdgeS003G026082P05LogK_exact : logRed q11EdgeS003G026082P05LogArgument = q11EdgeS003G026082P05LogK := by
  have hBridge1 : q11EdgeS003G026082P05LogArgument = N3.frac (58656598642748902478786853021129375686489) (25745832405963674192819587652500506250000) := rfl
  have hInt2 : (25745832405963674192819587652500506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6092207011966697671403985351802028684409 : Int) * 58656598642748902478786853021129375686489 + (-13879844159425829125661463440024403051425 : Int) * 25745832405963674192819587652500506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P05LogArgument.num = (58656598642748902478786853021129375686489 : Int) ∧ q11EdgeS003G026082P05LogArgument.den = (25745832405963674192819587652500506250000 : Nat) := N3.canonical hInt2 (6092207011966697671403985351802028684409) (-13879844159425829125661463440024403051425) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 58656598642748902478786853021129375686489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (58656598642748902478786853021129375686489 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 58656598642748902478786853021129375686489 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 25745832405963674192819587652500506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25745832405963674192819587652500506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25745832405963674192819587652500506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51491664811927348385639175305001012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58656598642748902478786853021129375686489 : Int) * 1 * (51491664811927348385639175305001012500000 : Int) = (58656598642748902478786853021129375686489 : Int) * 25745832405963674192819587652500506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P05LogArgument / pow2z (1 : Int)) = N3.frac (58656598642748902478786853021129375686489) (51491664811927348385639175305001012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51491664811927348385639175305001012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51491664811927348385639175305001012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (58656598642748902478786853021129375686489 : Int) * 3 ≤ (4 : Int) * 51491664811927348385639175305001012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29996863319462686106196142156615922940533 rfl
  have hBridge42 : (q11EdgeS003G026082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51491664811927348385639175305001012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51491664811927348385639175305001012499999 rfl
  have hInt45 : (2 : Int) * 51491664811927348385639175305001012500000 ≤ (58656598642748902478786853021129375686489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72986466304392010665082208453386102059467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 58656598642748902478786853021129375686489 : Int) - (Nat.log2 25745832405963674192819587652500506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G026082P05LogDown_exact : rdn (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK) = q11EdgeS003G026082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogArgument = N3.frac (58656598642748902478786853021129375686489) (25745832405963674192819587652500506250000) := rfl
  have hInt10 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51491664811927348385639175305001012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58656598642748902478786853021129375686489 : Int) * 1 * (51491664811927348385639175305001012500000 : Int) = (58656598642748902478786853021129375686489 : Int) * 25745832405963674192819587652500506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK) = N3.frac (58656598642748902478786853021129375686489) (51491664811927348385639175305001012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51491664811927348385639175305001012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1252505866513 : Int) * 51491664811927348385639175305001012500000 ≤ (58656598642748902478786853021129375686489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32343396330987124261418959287313427818464 rfl
  have hInt18 : (58656598642748902478786853021129375686489 : Int) * 1099511627776 < ((1252505866513 : Int)+1) * 51491664811927348385639175305001012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19148268480940224124220216017687584681535 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK)) = N3.frac (1252505866513) 1099511627776 := root129_rdn_cert (1252505866513 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P05LogDown = N3.frac (1252505866513) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1252505866513 : Int) * 1099511627776 = (1252505866513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK)) = q11EdgeS003G026082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P05LogUp_exact : rup (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK) = q11EdgeS003G026082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogArgument = N3.frac (58656598642748902478786853021129375686489) (25745832405963674192819587652500506250000) := rfl
  have hInt10 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51491664811927348385639175305001012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58656598642748902478786853021129375686489 : Int) * 1 * (51491664811927348385639175305001012500000 : Int) = (58656598642748902478786853021129375686489 : Int) * 25745832405963674192819587652500506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK) = N3.frac (58656598642748902478786853021129375686489) (51491664811927348385639175305001012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51491664811927348385639175305001012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1252505866514 : Int)-1) * 51491664811927348385639175305001012500000 < (58656598642748902478786853021129375686489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32343396330987124261418959287313427818463 rfl
  have hInt18 : (58656598642748902478786853021129375686489 : Int) * 1099511627776 ≤ (1252505866514 : Int) * 51491664811927348385639175305001012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19148268480940224124220216017687584681536 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK)) = N3.frac (1252505866514) 1099511627776 := root129_rup_cert (1252505866514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P05LogUp = N3.frac (626252933257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1252505866514 : Int) * 549755813888 = (626252933257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P05LogArgument / pow2z q11EdgeS003G026082P05LogK)) = q11EdgeS003G026082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P05LogY_exact : logCoordinate q11EdgeS003G026082P05LogDown = q11EdgeS003G026082P05LogY := by
  have hBridge1 : q11EdgeS003G026082P05LogDown = N3.frac (1252505866513) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1252505866513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (152994238737 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P05LogDown - (1 : Rat)) = N3.frac (152994238737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1252505866513 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2352017494289 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P05LogDown + (1 : Rat)) = N3.frac (2352017494289) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152994238737 : Int) * 1099511627776 * (2352017494289 : Int) = (152994238737 : Int) * 1099511627776 * (2352017494289 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P05LogDown - (1 : Rat)) / (q11EdgeS003G026082P05LogDown + (1 : Rat))) = N3.frac (152994238737) (2352017494289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P05LogDown = ((q11EdgeS003G026082P05LogDown - (1 : Rat)) / (q11EdgeS003G026082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P05LogDown = N3.frac (152994238737) (2352017494289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt23 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152994238737 : Int) * 2352017494289 = (152994238737 : Int) * 2352017494289 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P05LogDown = q11EdgeS003G026082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P05LogH0 : Rat := ((1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932 : Rat) / 1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385)
def q11EdgeS003G026082P05LogH1 : Rat := ((361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489 : Rat) / 1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555)
def q11EdgeS003G026082P05LogH2 : Rat := ((13075217804456830858193809136244275379392385798242488618741347498743816677472 : Rat) / 65178448098110366026784293534708107231421835827235290413918792562815835317985)
def q11EdgeS003G026082P05LogH3 : Rat := ((337743277331895639696443803980782609449098706057975 : Rat) / 2356421171013501419748191139367699524908741087810957)
def q11EdgeS003G026082P05LogH4 : Rat := ((61062514361636994985967252 : Rat) / 547666643050709108613936579)
def q11EdgeS003G026082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P05LogP1 : Rat := ((23407237086714151355169 : Rat) / 5531986293441506147615521)
def q11EdgeS003G026082P05LogP2 : Rat := ((547898748033646391567967961353157719183018561 : Rat) / 30602872350824693762963521290489604219594040101441)
def q11EdgeS003G026082P05LogP3 : Rat := ((12824795894737420025923444399192259242039857486617499098870230291809 : Rat) / 169294670384702249420218944245995083717978794356455299776412448215106065761)
def q11EdgeS003G026082P05LogP4 : Rat := ((300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721 : Rat) / 936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481)
def q11EdgeS003G026082P05LogP5 : Rat := ((7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849 : Rat) / 5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601)
def q11EdgeS003G026082P05LogP6 : Rat := ((164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481 : Rat) / 28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121)
theorem q11EdgeS003G026082P05LogH6_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 6 0 = q11EdgeS003G026082P05LogH6 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P05LogH5_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 5 1 = q11EdgeS003G026082P05LogH5 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23407237086714151355169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5531986293441506147615521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH6)) = q11EdgeS003G026082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 5 0 q11EdgeS003G026082P05LogH6 q11EdgeS003G026082P05LogH5 q11EdgeS003G026082P05LogH6_exact hBridge32
theorem q11EdgeS003G026082P05LogH4_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 4 2 = q11EdgeS003G026082P05LogH4 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH4 = N3.frac (61062514361636994985967252) (547666643050709108613936579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60851849227856567623770731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23407237086714151355169 : Int) * (1 : Int) * (60851849227856567623770731 : Int) = (23407237086714151355169 : Int) * 5531986293441506147615521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH5) = N3.frac (23407237086714151355169) (60851849227856567623770731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60851849227856567623770731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (547666643050709108613936579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60851849227856567623770731 + (23407237086714151355169 : Int) * 9) * (547666643050709108613936579 : Int) = (61062514361636994985967252 : Int) * 9 * 60851849227856567623770731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH5)) = N3.frac (61062514361636994985967252) (547666643050709108613936579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547666643050709108613936579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547666643050709108613936579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61062514361636994985967252 : Int) * 547666643050709108613936579 = (61062514361636994985967252 : Int) * 547666643050709108613936579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH5)) = q11EdgeS003G026082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 4 1 q11EdgeS003G026082P05LogH5 q11EdgeS003G026082P05LogH4 q11EdgeS003G026082P05LogH5_exact hBridge32
theorem q11EdgeS003G026082P05LogH3_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 3 3 = q11EdgeS003G026082P05LogH3 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH3 = N3.frac (337743277331895639696443803980782609449098706057975) (2356421171013501419748191139367699524908741087810957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P05LogH4 = N3.frac (61062514361636994985967252) (547666643050709108613936579) := rfl
  have hInt19 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547666643050709108613936579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (336631595859071631392598734195385646415534441115851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23407237086714151355169 : Int) * (61062514361636994985967252 : Int) * (336631595859071631392598734195385646415534441115851 : Int) = (158811638974858329120724255056709004794894991732 : Int) * 5531986293441506147615521 * 547666643050709108613936579 := rfl
  have hBridge23 : ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH4) = N3.frac (158811638974858329120724255056709004794894991732) (336631595859071631392598734195385646415534441115851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336631595859071631392598734195385646415534441115851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2356421171013501419748191139367699524908741087810957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 336631595859071631392598734195385646415534441115851 + (158811638974858329120724255056709004794894991732 : Int) * 7) * (2356421171013501419748191139367699524908741087810957 : Int) = (337743277331895639696443803980782609449098706057975 : Int) * 7 * 336631595859071631392598734195385646415534441115851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH4)) = N3.frac (337743277331895639696443803980782609449098706057975) (2356421171013501419748191139367699524908741087810957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2356421171013501419748191139367699524908741087810957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2356421171013501419748191139367699524908741087810957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337743277331895639696443803980782609449098706057975 : Int) * 2356421171013501419748191139367699524908741087810957 = (337743277331895639696443803980782609449098706057975 : Int) * 2356421171013501419748191139367699524908741087810957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH4)) = q11EdgeS003G026082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 3 2 q11EdgeS003G026082P05LogH4 q11EdgeS003G026082P05LogH3 q11EdgeS003G026082P05LogH4_exact hBridge32
theorem q11EdgeS003G026082P05LogH2_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 2 4 = q11EdgeS003G026082P05LogH2 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH2 = N3.frac (13075217804456830858193809136244275379392385798242488618741347498743816677472) (65178448098110366026784293534708107231421835827235290413918792562815835317985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P05LogH3 = N3.frac (337743277331895639696443803980782609449098706057975) (2356421171013501419748191139367699524908741087810957) := rfl
  have hInt19 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2356421171013501419748191139367699524908741087810957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13035689619622073205356858706941621446284367165447058082783758512563167063597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23407237086714151355169 : Int) * (337743277331895639696443803980782609449098706057975 : Int) * (13035689619622073205356858706941621446284367165447058082783758512563167063597 : Int) = (7905636966951530567390085860530786621603726559086107191517797236129922775 : Int) * 5531986293441506147615521 * 2356421171013501419748191139367699524908741087810957 := rfl
  have hBridge23 : ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH3) = N3.frac (7905636966951530567390085860530786621603726559086107191517797236129922775) (13035689619622073205356858706941621446284367165447058082783758512563167063597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13035689619622073205356858706941621446284367165447058082783758512563167063597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65178448098110366026784293534708107231421835827235290413918792562815835317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13035689619622073205356858706941621446284367165447058082783758512563167063597 + (7905636966951530567390085860530786621603726559086107191517797236129922775 : Int) * 5) * (65178448098110366026784293534708107231421835827235290413918792562815835317985 : Int) = (13075217804456830858193809136244275379392385798242488618741347498743816677472 : Int) * 5 * 13035689619622073205356858706941621446284367165447058082783758512563167063597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH3)) = N3.frac (13075217804456830858193809136244275379392385798242488618741347498743816677472) (65178448098110366026784293534708107231421835827235290413918792562815835317985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65178448098110366026784293534708107231421835827235290413918792562815835317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65178448098110366026784293534708107231421835827235290413918792562815835317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13075217804456830858193809136244275379392385798242488618741347498743816677472 : Int) * 65178448098110366026784293534708107231421835827235290413918792562815835317985 = (13075217804456830858193809136244275379392385798242488618741347498743816677472 : Int) * 65178448098110366026784293534708107231421835827235290413918792562815835317985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH3)) = q11EdgeS003G026082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 2 3 q11EdgeS003G026082P05LogH3 q11EdgeS003G026082P05LogH2 q11EdgeS003G026082P05LogH3_exact hBridge32
theorem q11EdgeS003G026082P05LogH1_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 1 5 = q11EdgeS003G026082P05LogH1 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH1 = N3.frac (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489) (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P05LogH2 = N3.frac (13075217804456830858193809136244275379392385798242488618741347498743816677472) (65178448098110366026784293534708107231421835827235290413918792562815835317985) := rfl
  have hInt19 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65178448098110366026784293534708107231421835827235290413918792562815835317985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (360566281506535149588738471938735991805998057031346903594614267415898556928605100418492042924556445185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23407237086714151355169 : Int) * (13075217804456830858193809136244275379392385798242488618741347498743816677472 : Int) * (360566281506535149588738471938735991805998057031346903594614267415898556928605100418492042924556445185 : Int) = (306054723109347111864126018794840755478005155619852787151150326879758796433428944331967931793052768 : Int) * 5531986293441506147615521 * 65178448098110366026784293534708107231421835827235290413918792562815835317985 := rfl
  have hBridge23 : ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH2) = N3.frac (306054723109347111864126018794840755478005155619852787151150326879758796433428944331967931793052768) (360566281506535149588738471938735991805998057031346903594614267415898556928605100418492042924556445185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (360566281506535149588738471938735991805998057031346903594614267415898556928605100418492042924556445185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 360566281506535149588738471938735991805998057031346903594614267415898556928605100418492042924556445185 + (306054723109347111864126018794840755478005155619852787151150326879758796433428944331967931793052768 : Int) * 3) * (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 : Int) = (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489 : Int) * 3 * 360566281506535149588738471938735991805998057031346903594614267415898556928605100418492042924556445185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH2)) = N3.frac (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489) (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489 : Int) * 1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 = (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489 : Int) * 1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH2)) = q11EdgeS003G026082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 1 4 q11EdgeS003G026082P05LogH2 q11EdgeS003G026082P05LogH1 q11EdgeS003G026082P05LogH2_exact hBridge32
theorem q11EdgeS003G026082P05LogH0_exact : hsum (q11EdgeS003G026082P05LogY ^ 2) 0 6 = q11EdgeS003G026082P05LogH0 := by
  have hBridge1 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt2 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge6 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge8 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P05LogH0 = N3.frac (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932) (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P05LogH1 = N3.frac (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489) (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555) := rfl
  have hInt19 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23407237086714151355169 : Int) * (361484445675863190924330849995120514072432072498206461956067718396537833317905387251487946719935603489 : Int) * (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) = (2820450707698123941472742717217381091431381956586052754793736600302241143225394257897993815681014855627074357598027064861547 : Int) * 5531986293441506147615521 * 1081698844519605448766215415816207975417994171094040710783842802247695670785815301255476128773669335555 := rfl
  have hBridge23 : ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH1) = N3.frac (2820450707698123941472742717217381091431381956586052754793736600302241143225394257897993815681014855627074357598027064861547) (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 + (2820450707698123941472742717217381091431381956586052754793736600302241143225394257897993815681014855627074357598027064861547 : Int) * 1) * (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) = (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932 : Int) * 1 * 1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH1)) = N3.frac (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932) (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932 : Int) * 1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 = (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932 : Int) * 1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P05LogY ^ 2) * q11EdgeS003G026082P05LogH1)) = q11EdgeS003G026082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 0 5 q11EdgeS003G026082P05LogH1 q11EdgeS003G026082P05LogH0 q11EdgeS003G026082P05LogH1_exact hBridge32
theorem q11EdgeS003G026082P05LogP0_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P05LogP0 := by
  have hBridge1 : q11EdgeS003G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P05LogP1_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P05LogP1 := by
  have hBridge1 : q11EdgeS003G026082P05LogP1 = N3.frac (23407237086714151355169) (5531986293441506147615521) := rfl
  have hBridge2 : q11EdgeS003G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt4 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge8 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge10 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23407237086714151355169 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 1 * 5531986293441506147615521 := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogP0 * (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23407237086714151355169 : Int) * 5531986293441506147615521 = (23407237086714151355169 : Int) * 5531986293441506147615521 := rfl
  have hBridge19 : (q11EdgeS003G026082P05LogP0 * (q11EdgeS003G026082P05LogY ^ 2)) = q11EdgeS003G026082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 0 q11EdgeS003G026082P05LogP0 q11EdgeS003G026082P05LogP1 q11EdgeS003G026082P05LogP0_exact hBridge19
theorem q11EdgeS003G026082P05LogP2_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P05LogP2 := by
  have hBridge1 : q11EdgeS003G026082P05LogP2 = N3.frac (547898748033646391567967961353157719183018561) (30602872350824693762963521290489604219594040101441) := rfl
  have hBridge2 : q11EdgeS003G026082P05LogP1 = N3.frac (23407237086714151355169) (5531986293441506147615521) := rfl
  have hBridge3 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt4 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge8 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge10 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge9.trans hBridge8
  have hInt11 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30602872350824693762963521290489604219594040101441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23407237086714151355169 : Int) * (23407237086714151355169 : Int) * (30602872350824693762963521290489604219594040101441 : Int) = (547898748033646391567967961353157719183018561 : Int) * 5531986293441506147615521 * 5531986293441506147615521 := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogP1 * (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (547898748033646391567967961353157719183018561) (30602872350824693762963521290489604219594040101441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30602872350824693762963521290489604219594040101441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30602872350824693762963521290489604219594040101441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (547898748033646391567967961353157719183018561 : Int) * 30602872350824693762963521290489604219594040101441 = (547898748033646391567967961353157719183018561 : Int) * 30602872350824693762963521290489604219594040101441 := rfl
  have hBridge19 : (q11EdgeS003G026082P05LogP1 * (q11EdgeS003G026082P05LogY ^ 2)) = q11EdgeS003G026082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 1 q11EdgeS003G026082P05LogP1 q11EdgeS003G026082P05LogP2 q11EdgeS003G026082P05LogP1_exact hBridge19
theorem q11EdgeS003G026082P05LogP3_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P05LogP3 := by
  have hBridge1 : q11EdgeS003G026082P05LogP3 = N3.frac (12824795894737420025923444399192259242039857486617499098870230291809) (169294670384702249420218944245995083717978794356455299776412448215106065761) := rfl
  have hBridge2 : q11EdgeS003G026082P05LogP2 = N3.frac (547898748033646391567967961353157719183018561) (30602872350824693762963521290489604219594040101441) := rfl
  have hBridge3 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt4 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge8 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge10 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge9.trans hBridge8
  have hInt11 : (30602872350824693762963521290489604219594040101441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169294670384702249420218944245995083717978794356455299776412448215106065761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (547898748033646391567967961353157719183018561 : Int) * (23407237086714151355169 : Int) * (169294670384702249420218944245995083717978794356455299776412448215106065761 : Int) = (12824795894737420025923444399192259242039857486617499098870230291809 : Int) * 30602872350824693762963521290489604219594040101441 * 5531986293441506147615521 := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogP2 * (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (12824795894737420025923444399192259242039857486617499098870230291809) (169294670384702249420218944245995083717978794356455299776412448215106065761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169294670384702249420218944245995083717978794356455299776412448215106065761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169294670384702249420218944245995083717978794356455299776412448215106065761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12824795894737420025923444399192259242039857486617499098870230291809 : Int) * 169294670384702249420218944245995083717978794356455299776412448215106065761 = (12824795894737420025923444399192259242039857486617499098870230291809 : Int) * 169294670384702249420218944245995083717978794356455299776412448215106065761 := rfl
  have hBridge19 : (q11EdgeS003G026082P05LogP2 * (q11EdgeS003G026082P05LogY ^ 2)) = q11EdgeS003G026082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 2 q11EdgeS003G026082P05LogP2 q11EdgeS003G026082P05LogP3 q11EdgeS003G026082P05LogP2_exact hBridge19
theorem q11EdgeS003G026082P05LogP4_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P05LogP4 := by
  have hBridge1 : q11EdgeS003G026082P05LogP4 = N3.frac (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721) (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481) := rfl
  have hBridge2 : q11EdgeS003G026082P05LogP3 = N3.frac (12824795894737420025923444399192259242039857486617499098870230291809) (169294670384702249420218944245995083717978794356455299776412448215106065761) := rfl
  have hBridge3 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt4 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge8 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge10 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge9.trans hBridge8
  have hInt11 : (169294670384702249420218944245995083717978794356455299776412448215106065761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12824795894737420025923444399192259242039857486617499098870230291809 : Int) * (23407237086714151355169 : Int) * (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 : Int) = (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721 : Int) * 169294670384702249420218944245995083717978794356455299776412448215106065761 * 5531986293441506147615521 := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogP3 * (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721) (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721 : Int) * 936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 = (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721 : Int) * 936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 := rfl
  have hBridge19 : (q11EdgeS003G026082P05LogP3 * (q11EdgeS003G026082P05LogY ^ 2)) = q11EdgeS003G026082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 3 q11EdgeS003G026082P05LogP3 q11EdgeS003G026082P05LogP4 q11EdgeS003G026082P05LogP3_exact hBridge19
theorem q11EdgeS003G026082P05LogP5_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P05LogP5 := by
  have hBridge1 : q11EdgeS003G026082P05LogP5 = N3.frac (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849) (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601) := rfl
  have hBridge2 : q11EdgeS003G026082P05LogP4 = N3.frac (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721) (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481) := rfl
  have hBridge3 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt4 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge8 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge10 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge9.trans hBridge8
  have hInt11 : (936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300193038096837135630746885524560025902732977397585402603626352451200038108340511670510721 : Int) * (23407237086714151355169 : Int) * (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 : Int) = (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849 : Int) * 936535796120870518412307719321392186509085862419082866479517577703632615398974286801278033570276481 * 5531986293441506147615521 := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogP4 * (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849) (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849 : Int) * 5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 = (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849 : Int) * 5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 := rfl
  have hBridge19 : (q11EdgeS003G026082P05LogP4 * (q11EdgeS003G026082P05LogY ^ 2)) = q11EdgeS003G026082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 4 q11EdgeS003G026082P05LogP4 q11EdgeS003G026082P05LogP5 q11EdgeS003G026082P05LogP4_exact hBridge19
theorem q11EdgeS003G026082P05LogP6_exact : (q11EdgeS003G026082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P05LogP6 := by
  have hBridge1 : q11EdgeS003G026082P05LogP6 = N3.frac (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481) (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121) := rfl
  have hBridge2 : q11EdgeS003G026082P05LogP5 = N3.frac (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849) (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601) := rfl
  have hBridge3 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hInt4 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge8 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge10 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge9.trans hBridge8
  have hInt11 : (5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7026689614513680325407185985792860146024562629226883301065075577360428757770906242845570180802997097416493266849 : Int) * (23407237086714151355169 : Int) * (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 : Int) = (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481 : Int) * 5180903187457984590534050964418257718345169889508404758636920819884201609903909563718172552773460616375833812352238856861601 * 5531986293441506147615521 := rfl
  have hBridge15 : (q11EdgeS003G026082P05LogP5 * (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481) (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481 : Int) * 28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 = (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481 : Int) * 28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 := rfl
  have hBridge19 : (q11EdgeS003G026082P05LogP5 * (q11EdgeS003G026082P05LogY ^ 2)) = q11EdgeS003G026082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05LogY ^ 2) 5 q11EdgeS003G026082P05LogP5 q11EdgeS003G026082P05LogP6 q11EdgeS003G026082P05LogP5_exact hBridge19
def q11EdgeS003G026082P05LogPositive : QI := ⟨((905367904061 : Rat) / 1099511627776), ((905367904063 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G026082P05LogPositive_exact : logPos q11EdgeS003G026082P05LogArgument q11EdgeS003G026082P05LogK = q11EdgeS003G026082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P05LogArgument q11EdgeS003G026082P05LogK q11EdgeS003G026082P05LogDown q11EdgeS003G026082P05LogUp q11EdgeS003G026082P05LogY q11EdgeS003G026082P05LogH0 q11EdgeS003G026082P05LogP6 q11EdgeS003G026082P05LogPositive
    q11EdgeS003G026082P05LogDown_exact q11EdgeS003G026082P05LogUp_exact q11EdgeS003G026082P05LogY_exact q11EdgeS003G026082P05LogH0_exact q11EdgeS003G026082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P05LogDown = N3.frac (1252505866513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P05LogUp = N3.frac (626252933257) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082P05LogY = N3.frac (152994238737) (2352017494289) := rfl
  have hBridge7 : q11EdgeS003G026082P05LogH0 = N3.frac (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932) (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385) := rfl
  have hBridge8 : q11EdgeS003G026082P05LogP6 = N3.frac (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481) (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1252505866513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252505866512 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2352017494289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2352017494288 rfl
  have hInt15 : (0 : Int) * 2352017494289 ≤ (152994238737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152994238737 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G026082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152994238737 : Int) * (1997468177879022191297082364018246602654321789417321884830008252255719860956230576289394426633463352160323092113209986956577932 : Int) * (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) = (305601123275983503439426702892159959350634485734934784570857101207291723180929985896438702509517323293556775853822490575847340180953751884 : Int) * 2352017494289 * 1994647727171324067355609621301029221562890407460735832075214515655417619813005182031496432817782337304696017755611959891716385 := rfl
  have hBridge21 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0) = N3.frac (305601123275983503439426702892159959350634485734934784570857101207291723180929985896438702509517323293556775853822490575847340180953751884) (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (305601123275983503439426702892159959350634485734934784570857101207291723180929985896438702509517323293556775853822490575847340180953751884 : Int) * (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) = (611202246551967006878853405784319918701268971469869569141714202414583446361859971792877405019034646587113551707644981151694680361907503768 : Int) * 1 * 4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) = N3.frac (611202246551967006878853405784319918701268971469869569141714202414583446361859971792877405019034646587113551707644981151694680361907503768) (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (67410433507717722219401394182430391106394575739974033228560849299510164534796244397109221181017077376791155928161203766011885508679202299500888340125327293909969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152994238737 : Int) * (164475389741673781877776514872829299897522314095977102942507432750005729952385422592680724439877045074006652709593969337345977292492481 : Int) * (67410433507717722219401394182430391106394575739974033228560849299510164534796244397109221181017077376791155928161203766011885508679202299500888340125327293909969 : Int) = (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * 2352017494289 * 28660685420664980875703135696724620063578983116866097216106228163988079841809071732536356487794928940191982034826532186476593318564605383175656509121 := rfl
  have hBridge31 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) = N3.frac (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497) (67410433507717722219401394182430391106394575739974033228560849299510164534796244397109221181017077376791155928161203766011885508679202299500888340125327293909969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2352017494289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (152994238737 : Int) * (152994238737 : Int) * (5531986293441506147615521 : Int) = (23407237086714151355169 : Int) * 2352017494289 * 2352017494289 := rfl
  have hBridge36 : (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) = N3.frac (23407237086714151355169) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G026082P05LogY ^ 2) = (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogY) := pow_two q11EdgeS003G026082P05LogY
  have hBridge38 : (q11EdgeS003G026082P05LogY ^ 2) = N3.frac (23407237086714151355169) (5531986293441506147615521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5531986293441506147615521 - (23407237086714151355169 : Int) * 1) * (5531986293441506147615521 : Int) = (5508579056354791996260352 : Int) * 1 * 5531986293441506147615521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2)) = N3.frac (5508579056354791996260352) (5531986293441506147615521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (67410433507717722219401394182430391106394575739974033228560849299510164534796244397109221181017077376791155928161203766011885508679202299500888340125327293909969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531986293441506147615521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (67125202866220289010651748167336703992933442333061533450194665293875788647112663720633566284954763194112330975185551665150724313692283246510818928235639658774528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5508579056354791996260352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * 5531986293441506147615521 * (67125202866220289010651748167336703992933442333061533450194665293875788647112663720633566284954763194112330975185551665150724313692283246510818928235639658774528 : Int) = (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * 67410433507717722219401394182430391106394575739974033228560849299510164534796244397109221181017077376791155928161203766011885508679202299500888340125327293909969 * (5508579056354791996260352 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))) = N3.frac (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497) (67125202866220289010651748167336703992933442333061533450194665293875788647112663720633566284954763194112330975185551665150724313692283246510818928235639658774528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (67125202866220289010651748167336703992933442333061533450194665293875788647112663720633566284954763194112330975185551665150724313692283246510818928235639658774528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * (33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 : Int) = (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * 1 * 67125202866220289010651748167336703992933442333061533450194665293875788647112663720633566284954763194112330975185551665150724313692283246510818928235639658774528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2)))) = N3.frac (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497) (33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G026082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G026082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G026082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((626252933257 : Int) * 1099511627776 - (1252505866513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G026082P05LogUp - q11EdgeS003G026082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1252505866513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1252505866513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1252505866513 : Int) = (1 : Int) * 1099511627776 * (1252505866513 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G026082P05LogUp - q11EdgeS003G026082P05LogDown) / q11EdgeS003G026082P05LogDown) = N3.frac (1) (1252505866513) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((611202246551967006878853405784319918701268971469869569141714202414583446361859971792877405019034646587113551707644981151694680361907503768 : Int) * 33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 - (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * 4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265) * (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) = (153038904297870179943309988897457818784940191609343445829285284943452397329862827261569251881191152405845246540463909903026197496658601969689426106530106679222893 : Int) * 4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 * 33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) = N3.frac (153038904297870179943309988897457818784940191609343445829285284943452397329862827261569251881191152405845246540463909903026197496658601969689426106530106679222893) (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G026082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((153038904297870179943309988897457818784940191609343445829285284943452397329862827261569251881191152405845246540463909903026197496658601969689426106530106679222893 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240) * (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 : Int) = (92246312498520074725910197472636285889408864708119708851521563503867700111182795732153111675681444109974289137589339389610979643471423325739368649754780588002681860817245402333 : Int) * 1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogK : Rat) * L2.lo)) = N3.frac (92246312498520074725910197472636285889408864708119708851521563503867700111182795732153111675681444109974289137589339389610979643471423325739368649754780588002681860817245402333) (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((611202246551967006878853405784319918701268971469869569141714202414583446361859971792877405019034646587113551707644981151694680361907503768 : Int) * 33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 + (25163787044498759342582204271185477103170098557584621218871607351551349086453206986783228263772659236978683657777867675133368139854175515891436497 : Int) * 4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265) * (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) = (153038904297871941408403103810611799539239174592740667736184315866937718342377435856005303605680227231823710626610498410882241947395861305459215898816219079777683 : Int) * 4691446349250746534716140803800506949877117704584114122909703520094016112700444888976692566593122240709192937594391095472315139615145225265 * 33562601433110144505325874083668351996466721166530766725097332646937894323556331860316783142477381597056165487592775832575362156846141623255409464117819829387264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) = N3.frac (153038904297871941408403103810611799539239174592740667736184315866937718342377435856005303605680227231823710626610498410882241947395861305459215898816219079777683) (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1252505866513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((153038904297871941408403103810611799539239174592740667736184315866937718342377435856005303605680227231823710626610498410882241947395861305459215898816219079777683 : Int) * 1252505866513 + (1 : Int) * 1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240) * (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) = (153038904298809814101510096705224333224564176127946738741737484597190699915258186543393019610581707748699987556350191723511633245401374949586760813145992598134163 : Int) * 1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 * 1252505866513 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogUp - q11EdgeS003G026082P05LogDown) / q11EdgeS003G026082P05LogDown)) = N3.frac (153038904298809814101510096705224333224564176127946738741737484597190699915258186543393019610581707748699987556350191723511633245401374949586760813145992598134163) (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G026082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((153038904298809814101510096705224333224564176127946738741737484597190699915258186543393019610581707748699987556350191723511633245401374949586760813145992598134163 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240) * (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 : Int) = (92246312498609685222371569739207842886451557856878757812429359876716866926060664949498024589072083124978049325298479230345690483773749540914756259437388322275181835186687740707 : Int) * 1174691050158855057686405592928392319876335240828576835378406642642826301324471615111087409986708355896965792065747154140137675489614956813939331244123694028554240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogUp - q11EdgeS003G026082P05LogDown) / q11EdgeS003G026082P05LogDown)) + ((q11EdgeS003G026082P05LogK : Rat) * L2.hi)) = N3.frac (92246312498609685222371569739207842886451557856878757812429359876716866926060664949498024589072083124978049325298479230345690483773749540914756259437388322275181835186687740707) (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (905367904061 : Int) * 112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 ≤ (92246312498520074725910197472636285889408864708119708851521563503867700111182795732153111675681444109974289137589339389610979643471423325739368649754780588002681860817245402333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69995542873054994171911207148273505974872086381431635978131307199234719127292288271253731584509895413635691594387598692168648257234511943914086758467381376638165971608858001408 rfl
  have hInt114 : (92246312498520074725910197472636285889408864708119708851521563503867700111182795732153111675681444109974289137589339389610979643471423325739368649754780588002681860817245402333 : Int) * 1099511627776 < ((905367904061 : Int)+1) * 112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42031725551823608589014619203692619501615573151933311853824282347238431252315066380301082752906596657226677186296601035856566461547432027141833961072613247361834028391141998591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogK : Rat) * L2.lo))) = N3.frac (905367904061) 1099511627776 := root129_rdn_cert (905367904061 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((905367904063 : Int)-1) * 112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 < (92246312498609685222371569739207842886451557856878757812429359876716866926060664949498024589072083124978049325298479230345690483773749540914756259437388322275181835186687740707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56496057278235300135780605397481342657329264265479268706711733204488806549033263854802927994691054091592977532738706769626914345300232026723934665371096724501990630577387077631 rfl
  have hInt118 : (92246312498609685222371569739207842886451557856878757812429359876716866926060664949498024589072083124978049325298479230345690483773749540914756259437388322275181835186687740707 : Int) * 1099511627776 ≤ (905367904063 : Int) * 112027268424878602760925826351966125476487659533364947831955589546473150379607354651554814337416492070862368780684199728025214718781943971055920719539994624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55531211146643302625145220954484782819158395267885679125243856341984343830574090796751886342725437979269391247945492958398300373481711944331986054168897899498009369422612922368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogUp - q11EdgeS003G026082P05LogDown) / q11EdgeS003G026082P05LogDown)) + ((q11EdgeS003G026082P05LogK : Rat) * L2.hi))) = N3.frac (905367904063) 1099511627776 := root129_rup_cert (905367904063 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G026082P05LogPositive.lo = N3.frac (905367904061) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G026082P05LogPositive.hi = N3.frac (905367904063) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (905367904061 : Int) * 1099511627776 = (905367904061 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogK : Rat) * L2.lo))) = q11EdgeS003G026082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (905367904063 : Int) * 1099511627776 = (905367904063 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P05LogY * q11EdgeS003G026082P05LogP6) / ((1 : Rat) - (q11EdgeS003G026082P05LogY ^ 2))))) + ((q11EdgeS003G026082P05LogUp - q11EdgeS003G026082P05LogDown) / q11EdgeS003G026082P05LogDown)) + ((q11EdgeS003G026082P05LogK : Rat) * L2.hi))) = q11EdgeS003G026082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G026082P05LogValue : QI := ⟨((905367904061 : Rat) / 1099511627776), ((905367904063 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G026082P05LogValue_exact : logI q11EdgeS003G026082P05LogArgument = q11EdgeS003G026082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P05LogArgument q11EdgeS003G026082P05LogK q11EdgeS003G026082P05LogPositive q11EdgeS003G026082P05LogValue q11EdgeS003G026082P05LogK_exact q11EdgeS003G026082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P05LogArgument = N3.frac (58656598642748902478786853021129375686489) (25745832405963674192819587652500506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25745832405963674192819587652500506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25745832405963674192819587652500506249999 rfl
  have hInt7 : (0 : Int) * 25745832405963674192819587652500506250000 < (58656598642748902478786853021129375686489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58656598642748902478786853021129375686488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P05LogPositive.lo = N3.frac (905367904061) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G026082P05LogPositive.hi = N3.frac (905367904063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G026082P05LogValue.lo = N3.frac (905367904061) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G026082P05LogValue.hi = N3.frac (905367904063) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (905367904061 : Int) * 1099511627776 = (905367904061 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G026082P05LogPositive.lo = q11EdgeS003G026082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (905367904063 : Int) * 1099511627776 = (905367904063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G026082P05LogPositive.hi = q11EdgeS003G026082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P05AtanMagnitude : Rat := ((234970202916339329317 : Rat) / 58699253693750000000)
def q11EdgeS003G026082P05AtanReduced : Rat := ((58699253693750000000 : Rat) / 234970202916339329317)
def q11EdgeS003G026082P05AtanRatio : Rat := ((-10187537725842901 : Rat) / 58740003844653371604)
def q11EdgeS003G026082P05AtanDown : Rat := ((-47673287 : Rat) / 274877906944)
def q11EdgeS003G026082P05AtanUp : Rat := ((-190693147 : Rat) / 1099511627776)
def q11EdgeS003G026082P05AtanIndex : Nat := 1
theorem q11EdgeS003G026082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P05AtanArgument = q11EdgeS003G026082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P05AtanArgument = N3.frac (234970202916339329317) (58699253693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt5 : (0 : Int) * 58699253693750000000 ≤ (234970202916339329317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234970202916339329317 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P05AtanMagnitude = N3.frac (234970202916339329317) (58699253693750000000) := rfl
  have hInt8 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (234970202916339329317 : Int) * 58699253693750000000 = (234970202916339329317 : Int) * 58699253693750000000 := rfl
  have hBridge11 : q11EdgeS003G026082P05AtanArgument = q11EdgeS003G026082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P05AtanMagnitude = q11EdgeS003G026082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P05AtanMagnitude = N3.frac (234970202916339329317) (58699253693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt5 : (1 : Int) * 58699253693750000000 < (234970202916339329317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176270949222589329316 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (58699253693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 58699253693750000000 * (234970202916339329317 : Int) = (58699253693750000000 : Int) * 1 * (234970202916339329317 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P05AtanMagnitude) = N3.frac (58699253693750000000) (234970202916339329317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P05AtanReduced = N3.frac (58699253693750000000) (234970202916339329317) := rfl
  have hInt14 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58699253693750000000 : Int) * 234970202916339329317 = (58699253693750000000 : Int) * 234970202916339329317 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P05AtanMagnitude) = q11EdgeS003G026082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P05AtanIndex_exact : atIdx q11EdgeS003G026082P05AtanReduced = q11EdgeS003G026082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P05AtanReduced = N3.frac (58699253693750000000) (234970202916339329317) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (234970202916339329317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234970202916339329316 rfl
  have hInt12 : (1 : Int) * 234970202916339329317 ≤ (58699253693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234623826633660670683 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (234970202916339329317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234970202916339329316 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (58699253693750000000 : Int) * 8 < (3 : Int) * 234970202916339329317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235316579199017987950 rfl
  have hBridge25 : q11EdgeS003G026082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P05AtanIndex]
theorem q11EdgeS003G026082P05AtanRatio_exact : (q11EdgeS003G026082P05AtanReduced - (q11EdgeS003G026082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P05AtanReduced * ((q11EdgeS003G026082P05AtanIndex : Rat) / 4)) = q11EdgeS003G026082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P05AtanReduced = N3.frac (58699253693750000000) (234970202916339329317) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (939880811665357317268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((58699253693750000000 : Int) * 4 - (1 : Int) * 234970202916339329317) * (939880811665357317268 : Int) = (-173188141339329317 : Int) * 234970202916339329317 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P05AtanReduced - ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-173188141339329317) (939880811665357317268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58699253693750000000 : Int) * (1 : Int) * (234970202916339329317 : Int) = (14674813423437500000 : Int) * 234970202916339329317 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P05AtanReduced * ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (14674813423437500000) (234970202916339329317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 234970202916339329317 + (14674813423437500000 : Int) * 1) * (234970202916339329317 : Int) = (249645016339776829317 : Int) * 1 * 234970202916339329317 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P05AtanReduced * ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (249645016339776829317) (234970202916339329317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (939880811665357317268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (234970202916339329317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58740003844653371604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249645016339776829317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-173188141339329317 : Int) * 234970202916339329317 * (58740003844653371604 : Int) = (-10187537725842901 : Int) * 939880811665357317268 * (249645016339776829317 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P05AtanReduced - ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P05AtanReduced * ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10187537725842901) (58740003844653371604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P05AtanRatio = N3.frac (-10187537725842901) (58740003844653371604) := rfl
  have hInt35 : (58740003844653371604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (58740003844653371604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10187537725842901 : Int) * 58740003844653371604 = (-10187537725842901 : Int) * 58740003844653371604 := rfl
  have hBridge38 : ((q11EdgeS003G026082P05AtanReduced - ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P05AtanReduced * ((q11EdgeS003G026082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P05AtanDown_exact : rdn q11EdgeS003G026082P05AtanRatio = q11EdgeS003G026082P05AtanDown := by
  have hBridge1 : q11EdgeS003G026082P05AtanRatio = N3.frac (-10187537725842901) (58740003844653371604) := rfl
  have hInt2 : 0 < (58740003844653371604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-190693148 : Int) * 58740003844653371604 ≤ (-10187537725842901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58698117099816551216 rfl
  have hInt4 : (-10187537725842901 : Int) * 1099511627776 < ((-190693148 : Int)+1) * 58740003844653371604 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41886744836820387 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P05AtanRatio) = N3.frac (-190693148) 1099511627776 := root129_rdn_cert (-190693148 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-190693148 : Int) * 274877906944 = (-47673287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P05AtanRatio) = q11EdgeS003G026082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P05AtanUp_exact : rup q11EdgeS003G026082P05AtanRatio = q11EdgeS003G026082P05AtanUp := by
  have hBridge1 : q11EdgeS003G026082P05AtanRatio = N3.frac (-10187537725842901) (58740003844653371604) := rfl
  have hInt2 : 0 < (58740003844653371604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-190693147 : Int)-1) * 58740003844653371604 < (-10187537725842901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58698117099816551215 rfl
  have hInt4 : (-10187537725842901 : Int) * 1099511627776 ≤ (-190693147 : Int) * 58740003844653371604 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41886744836820388 rfl
  have hBridge5 : (rup q11EdgeS003G026082P05AtanRatio) = N3.frac (-190693147) 1099511627776 := root129_rup_cert (-190693147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P05AtanUp = N3.frac (-190693147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-190693147 : Int) * 1099511627776 = (-190693147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P05AtanRatio) = q11EdgeS003G026082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P05AtanH0 : Rat := ((8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G026082P05AtanH1 : Rat := ((37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G026082P05AtanH2 : Rat := ((298931882222709379493142702849419340198110482497044023249707689071071253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G026082P05AtanH3 : Rat := ((565190073088846896766928722824109477118282778079 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G026082P05AtanH4 : Rat := ((831136480530376917151175 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G026082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P05AtanP1 : Rat := ((2272742293384369 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G026082P05AtanP2 : Rat := ((5165357532138041213983973528161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G026082P05AtanP3 : Rat := ((11739526523741636290468806425021737134218715409 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G026082P05AtanP4 : Rat := ((26680918434815195472776138158708240086046672102707606260041921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G026082P05AtanP5 : Rat := ((60638851753143176327911941183182854939080758393360489869434449720230906132849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G026082P05AtanP6 : Rat := ((137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G026082P05AtanH6_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 6 0 = q11EdgeS003G026082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P05AtanH5_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 5 1 = q11EdgeS003G026082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2272742293384369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH6)) = q11EdgeS003G026082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P05AtanDown ^ 2) 5 0 q11EdgeS003G026082P05AtanH6 q11EdgeS003G026082P05AtanH5 q11EdgeS003G026082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b2681fd61480104 : q11EdgeS003G026082P05AtanH4 = N3.frac (831136480530376917151175) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanH4_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 4 2 = q11EdgeS003G026082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH4 = N3.frac (831136480530376917151175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9b2681fd61480104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2272742293384369 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-2272742293384369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH5) = N3.frac (-2272742293384369) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-2272742293384369 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831136480530376917151175 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH5)) = N3.frac (831136480530376917151175) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831136480530376917151175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831136480530376917151175 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH5)) = q11EdgeS003G026082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P05AtanDown ^ 2) 4 1 q11EdgeS003G026082P05AtanH5 q11EdgeS003G026082P05AtanH4 q11EdgeS003G026082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21aa150d2770a11e : q11EdgeS003G026082P05AtanH3 = N3.frac (565190073088846896766928722824109477118282778079) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanH3_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 3 3 = q11EdgeS003G026082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH3 = N3.frac (565190073088846896766928722824109477118282778079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21aa150d2770a11e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P05AtanH4 = N3.frac (831136480530376917151175) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9b2681fd61480104
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2272742293384369 : Int) * (831136480530376917151175 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-1888959030876021788725412942412754983575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH4) = N3.frac (-1888959030876021788725412942412754983575) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-1888959030876021788725412942412754983575 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565190073088846896766928722824109477118282778079 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH4)) = N3.frac (565190073088846896766928722824109477118282778079) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565190073088846896766928722824109477118282778079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565190073088846896766928722824109477118282778079 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH4)) = q11EdgeS003G026082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P05AtanDown ^ 2) 3 2 q11EdgeS003G026082P05AtanH4 q11EdgeS003G026082P05AtanH3 q11EdgeS003G026082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_592806a141d91219 : q11EdgeS003G026082P05AtanH2 = N3.frac (298931882222709379493142702849419340198110482497044023249707689071071253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanH2_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 2 4 = q11EdgeS003G026082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH2 = N3.frac (298931882222709379493142702849419340198110482497044023249707689071071253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_592806a141d91219
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P05AtanH3 = N3.frac (565190073088846896766928722824109477118282778079) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_21aa150d2770a11e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2272742293384369 : Int) * (565190073088846896766928722824109477118282778079 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-1284531382910025032087090864942235634972017168884153828274447151 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH3) = N3.frac (-1284531382910025032087090864942235634972017168884153828274447151) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-1284531382910025032087090864942235634972017168884153828274447151 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298931882222709379493142702849419340198110482497044023249707689071071253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH3)) = N3.frac (298931882222709379493142702849419340198110482497044023249707689071071253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298931882222709379493142702849419340198110482497044023249707689071071253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298931882222709379493142702849419340198110482497044023249707689071071253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH3)) = q11EdgeS003G026082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P05AtanDown ^ 2) 2 3 q11EdgeS003G026082P05AtanH3 q11EdgeS003G026082P05AtanH2 q11EdgeS003G026082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c260a7b550c6bc9 : q11EdgeS003G026082P05AtanH1 = N3.frac (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanH1_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 1 5 = q11EdgeS003G026082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH1 = N3.frac (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7c260a7b550c6bc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P05AtanH2 = N3.frac (298931882222709379493142702849419340198110482497044023249707689071071253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_592806a141d91219
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2272742293384369 : Int) * (298931882222709379493142702849419340198110482497044023249707689071071253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-679395131568546600459912905736606712511929154630275727169392279011584414250161715444357 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH2) = N3.frac (-679395131568546600459912905736606712511929154630275727169392279011584414250161715444357) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-679395131568546600459912905736606712511929154630275727169392279011584414250161715444357 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH2)) = N3.frac (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH2)) = q11EdgeS003G026082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P05AtanDown ^ 2) 1 4 q11EdgeS003G026082P05AtanH2 q11EdgeS003G026082P05AtanH1 q11EdgeS003G026082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9c8f0f1a3ef0129 : q11EdgeS003G026082P05AtanH0 = N3.frac (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanH0_exact : hsum (-q11EdgeS003G026082P05AtanDown ^ 2) 0 6 = q11EdgeS003G026082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge8 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (-2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P05AtanH0 = N3.frac (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d9c8f0f1a3ef0129
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P05AtanH1 = N3.frac (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7c260a7b550c6bc9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2272742293384369 : Int) * (37644424163266171305694275861892402679624423403017347281480148334676687408042048080107468064123 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-85556074905955514213844867477930293704128677349341068978282883517368469088649054656341408632982005446377893387 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH1) = N3.frac (-85556074905955514213844867477930293704128677349341068978282883517368469088649054656341408632982005446377893387) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-85556074905955514213844867477930293704128677349341068978282883517368469088649054656341408632982005446377893387 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH1)) = N3.frac (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P05AtanDown ^ 2)) * q11EdgeS003G026082P05AtanH1)) = q11EdgeS003G026082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P05AtanDown ^ 2) 0 5 q11EdgeS003G026082P05AtanH1 q11EdgeS003G026082P05AtanH0 q11EdgeS003G026082P05AtanH1_exact hBridge33
theorem q11EdgeS003G026082P05AtanP0_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2605695807f5c816 : q11EdgeS003G026082P05AtanP1 = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanP1_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP1 = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2605695807f5c816
  have hBridge2 : q11EdgeS003G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge10 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2272742293384369 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05AtanP0 * (q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2272742293384369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (2272742293384369 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P05AtanP0 * (q11EdgeS003G026082P05AtanDown ^ 2)) = q11EdgeS003G026082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05AtanDown ^ 2) 0 q11EdgeS003G026082P05AtanP0 q11EdgeS003G026082P05AtanP1 q11EdgeS003G026082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63660bd69ea57a4e : q11EdgeS003G026082P05AtanP2 = N3.frac (5165357532138041213983973528161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanP2_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP2 = N3.frac (5165357532138041213983973528161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63660bd69ea57a4e
  have hBridge2 : q11EdgeS003G026082P05AtanP1 = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2605695807f5c816
  have hBridge3 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge10 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2272742293384369 : Int) * (2272742293384369 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (5165357532138041213983973528161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05AtanP1 * (q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (5165357532138041213983973528161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5165357532138041213983973528161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (5165357532138041213983973528161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P05AtanP1 * (q11EdgeS003G026082P05AtanDown ^ 2)) = q11EdgeS003G026082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05AtanDown ^ 2) 1 q11EdgeS003G026082P05AtanP1 q11EdgeS003G026082P05AtanP2 q11EdgeS003G026082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f957b92d1d0f5b1c : q11EdgeS003G026082P05AtanP3 = N3.frac (11739526523741636290468806425021737134218715409) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanP3_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP3 = N3.frac (11739526523741636290468806425021737134218715409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f957b92d1d0f5b1c
  have hBridge2 : q11EdgeS003G026082P05AtanP2 = N3.frac (5165357532138041213983973528161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63660bd69ea57a4e
  have hBridge3 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge10 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5165357532138041213983973528161 : Int) * (2272742293384369 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (11739526523741636290468806425021737134218715409 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05AtanP2 * (q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (11739526523741636290468806425021737134218715409) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11739526523741636290468806425021737134218715409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (11739526523741636290468806425021737134218715409 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P05AtanP2 * (q11EdgeS003G026082P05AtanDown ^ 2)) = q11EdgeS003G026082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05AtanDown ^ 2) 2 q11EdgeS003G026082P05AtanP2 q11EdgeS003G026082P05AtanP3 q11EdgeS003G026082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9003141c2e42ffd6 : q11EdgeS003G026082P05AtanP4 = N3.frac (26680918434815195472776138158708240086046672102707606260041921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanP4_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP4 = N3.frac (26680918434815195472776138158708240086046672102707606260041921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9003141c2e42ffd6
  have hBridge2 : q11EdgeS003G026082P05AtanP3 = N3.frac (11739526523741636290468806425021737134218715409) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f957b92d1d0f5b1c
  have hBridge3 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge10 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11739526523741636290468806425021737134218715409 : Int) * (2272742293384369 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (26680918434815195472776138158708240086046672102707606260041921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05AtanP3 * (q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (26680918434815195472776138158708240086046672102707606260041921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26680918434815195472776138158708240086046672102707606260041921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (26680918434815195472776138158708240086046672102707606260041921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P05AtanP3 * (q11EdgeS003G026082P05AtanDown ^ 2)) = q11EdgeS003G026082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05AtanDown ^ 2) 3 q11EdgeS003G026082P05AtanP3 q11EdgeS003G026082P05AtanP4 q11EdgeS003G026082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f8ae3b0d9b5d8b1 : q11EdgeS003G026082P05AtanP5 = N3.frac (60638851753143176327911941183182854939080758393360489869434449720230906132849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanP5_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP5 = N3.frac (60638851753143176327911941183182854939080758393360489869434449720230906132849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f8ae3b0d9b5d8b1
  have hBridge2 : q11EdgeS003G026082P05AtanP4 = N3.frac (26680918434815195472776138158708240086046672102707606260041921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9003141c2e42ffd6
  have hBridge3 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge10 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26680918434815195472776138158708240086046672102707606260041921 : Int) * (2272742293384369 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (60638851753143176327911941183182854939080758393360489869434449720230906132849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05AtanP4 * (q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (60638851753143176327911941183182854939080758393360489869434449720230906132849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60638851753143176327911941183182854939080758393360489869434449720230906132849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (60638851753143176327911941183182854939080758393360489869434449720230906132849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P05AtanP4 * (q11EdgeS003G026082P05AtanDown ^ 2)) = q11EdgeS003G026082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05AtanDown ^ 2) 4 q11EdgeS003G026082P05AtanP4 q11EdgeS003G026082P05AtanP5 q11EdgeS003G026082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c2224375261eaed : q11EdgeS003G026082P05AtanP6 = N3.frac (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanP6_exact : (q11EdgeS003G026082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P05AtanP6 = N3.frac (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7c2224375261eaed
  have hBridge2 : q11EdgeS003G026082P05AtanP5 = N3.frac (60638851753143176327911941183182854939080758393360489869434449720230906132849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f8ae3b0d9b5d8b1
  have hBridge3 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-47673287 : Int) * (-47673287 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (2272742293384369 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P05AtanDown ^ 2) = (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanDown) := pow_two q11EdgeS003G026082P05AtanDown
  have hBridge10 : (q11EdgeS003G026082P05AtanDown ^ 2) = N3.frac (2272742293384369) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60638851753143176327911941183182854939080758393360489869434449720230906132849 : Int) * (2272742293384369 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P05AtanP5 * (q11EdgeS003G026082P05AtanDown ^ 2)) = N3.frac (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P05AtanP5 * (q11EdgeS003G026082P05AtanDown ^ 2)) = q11EdgeS003G026082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P05AtanDown ^ 2) 5 q11EdgeS003G026082P05AtanP5 q11EdgeS003G026082P05AtanP6 q11EdgeS003G026082P05AtanP5_exact hBridge19
def q11EdgeS003G026082P05AtanSeries : QI := ⟨((-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303 : Rat) / (45045 * 2 ^ 494)), ((-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G026082P05AtanShifted : QI := ⟨((53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G026082P05AtanPositive : QI := ⟨((291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193 : Rat) / (4295825958251953125 * 2 ^ 494)), ((291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G026082P05AtanValue : QI := ⟨((728971315329 : Rat) / 549755813888), ((364485657665 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_797a66ac6931d0f4 : q11EdgeS003G026082P05AtanSeries.lo = N3.frac (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a3bdb6d3f4db9f3 : q11EdgeS003G026082P05AtanSeries.hi = N3.frac (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanSeries_exact : atser q11EdgeS003G026082P05AtanRatio = q11EdgeS003G026082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P05AtanRatio q11EdgeS003G026082P05AtanDown q11EdgeS003G026082P05AtanUp q11EdgeS003G026082P05AtanH0 q11EdgeS003G026082P05AtanP6 q11EdgeS003G026082P05AtanSeries
    q11EdgeS003G026082P05AtanDown_exact q11EdgeS003G026082P05AtanUp_exact q11EdgeS003G026082P05AtanH0_exact q11EdgeS003G026082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P05AtanDown = N3.frac (-47673287) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G026082P05AtanUp = N3.frac (-190693147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P05AtanH0 = N3.frac (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d9c8f0f1a3ef0129
  have hBridge7 : q11EdgeS003G026082P05AtanP6 = N3.frac (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7c2224375261eaed
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-47673287 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47673286 rfl
  have hBridge11 : q11EdgeS003G026082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-47673287 : Int) * (8532996881350604498453665407842483886732287331631495944686483312074080603771395584385347379482105910480179927772926453 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-406796009294732315878272647190046785125063826127332484410374843957218209884727024084935384216748346434717925508357993623761011 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanH0) = N3.frac (-406796009294732315878272647190046785125063826127332484410374843957218209884727024084935384216748346434717925508357993623761011) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082P05AtanDown) = N3.frac (47673287) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-47673287) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (47673287 : Int) * (137816483001633387334305794648731319693171588913184647744359300000975448098354432042134037281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) = N3.frac (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) / (13 : Rat)) = N3.frac (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-406796009294732315878272647190046785125063826127332484410374843957218209884727024084935384216748346434717925508357993623761011 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanH0) - (((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) / (13 : Rat))) = N3.frac (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-406796009294732315878272647190046785125063826127332484410374843957218209884727024084935384216748346434717925508357993623761011 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6570164747467489943170525094052032389621321098504269795910743540065602817146455066466652051765812647 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-399576286648983090420714434673247288953282667702887039580382057022492642047990950438406133518852974098271793317117928316053368090851511022171684562593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanH0) + (((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) / (13 : Rat))) = N3.frac (-399576286648983090420714434673247288953282667702887039580382057022492642047990950438406133518852974098271793317117928316053368090851511022171684562593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-190693147 : Int) * 274877906944 - (-47673287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G026082P05AtanUp - q11EdgeS003G026082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-399576286648983090420714434673247288953282667702887039580382057022492642047990950438406133518852974098271793317117928316053368090851511022171684562593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanH0) + (((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P05AtanUp - q11EdgeS003G026082P05AtanDown)) = N3.frac (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082P05AtanSeries.lo = N3.frac (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_797a66ac6931d0f4
  have hBridge53 : q11EdgeS003G026082P05AtanSeries.hi = N3.frac (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a3bdb6d3f4db9f3
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanH0) - (((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) / (13 : Rat))) = q11EdgeS003G026082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082P05AtanDown * q11EdgeS003G026082P05AtanH0) + (((-q11EdgeS003G026082P05AtanDown) * q11EdgeS003G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P05AtanUp - q11EdgeS003G026082P05AtanDown)) = q11EdgeS003G026082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_15fc0a4f698bbec4 : q11EdgeS003G026082P05AtanShifted.lo = N3.frac (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcab644c5c71cff0 : q11EdgeS003G026082P05AtanShifted.hi = N3.frac (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanShifted_exact : atanS q11EdgeS003G026082P05AtanReduced = q11EdgeS003G026082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P05AtanReduced q11EdgeS003G026082P05AtanRatio q11EdgeS003G026082P05AtanIndex q11EdgeS003G026082P05AtanSeries q11EdgeS003G026082P05AtanShifted
    q11EdgeS003G026082P05AtanIndex_exact q11EdgeS003G026082P05AtanRatio_exact q11EdgeS003G026082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P05AtanSeries.lo = N3.frac (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_797a66ac6931d0f4
  have hBridge9 : q11EdgeS003G026082P05AtanSeries.hi = N3.frac (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a3bdb6d3f4db9f3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-399576286648983090420714434673247288953282667748418281280331762328664380949771534898481888731487563783933246049772555838878301701465409740908766206303 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P05AtanSeries.lo) = N3.frac (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-399576284553594268923395242046412669669112155705461433682126567398190176634109559522053528320243317816577085433306870027780729049823278679071065073313 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P05AtanSeries.hi) = N3.frac (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P05AtanShifted.lo = N3.frac (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15fc0a4f698bbec4
  have hBridge21 : q11EdgeS003G026082P05AtanShifted.hi = N3.frac (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fcab644c5c71cff0
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P05AtanSeries.lo) = q11EdgeS003G026082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P05AtanSeries.hi) = q11EdgeS003G026082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c614681fb419ccd1 : q11EdgeS003G026082P05AtanPositive.lo = N3.frac (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddce23884ef9d34b : q11EdgeS003G026082P05AtanPositive.hi = N3.frac (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P05AtanPositive_exact : atanP q11EdgeS003G026082P05AtanMagnitude = q11EdgeS003G026082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P05AtanMagnitude q11EdgeS003G026082P05AtanReduced q11EdgeS003G026082P05AtanShifted q11EdgeS003G026082P05AtanPositive
    q11EdgeS003G026082P05AtanReduced_exact q11EdgeS003G026082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P05AtanMagnitude = N3.frac (234970202916339329317) (58699253693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt7 : (1 : Int) * 58699253693750000000 < (234970202916339329317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176270949222589329316 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P05AtanShifted.lo = N3.frac (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15fc0a4f698bbec4
  have hBridge24 : q11EdgeS003G026082P05AtanShifted.hi = N3.frac (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fcab644c5c71cff0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (53787978860607102094383621155457368605187784710725119590797729393772257483061779451597585899581998429089434551158907802285477443236825604284242634339257607981871187247 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P05AtanShifted.hi) = N3.frac (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (53787978860407270243749510901119758544162649234496602824563268303202209901924432102407064497246210473579794875397007691132301573618831499682534586480288970008541215441 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P05AtanShifted.lo) = N3.frac (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P05AtanPositive.lo = N3.frac (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c614681fb419ccd1
  have hBridge46 : q11EdgeS003G026082P05AtanPositive.hi = N3.frac (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddce23884ef9d34b
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P05AtanShifted.hi) = q11EdgeS003G026082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P05AtanShifted.lo) = q11EdgeS003G026082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P05AtanValue_exact : atanI q11EdgeS003G026082P05AtanArgument = q11EdgeS003G026082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P05AtanArgument q11EdgeS003G026082P05AtanMagnitude q11EdgeS003G026082P05AtanPositive q11EdgeS003G026082P05AtanValue
    q11EdgeS003G026082P05AtanMagnitude_exact q11EdgeS003G026082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P05AtanArgument = N3.frac (234970202916339329317) (58699253693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (58699253693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58699253693749999999 rfl
  have hInt7 : (0 : Int) * 58699253693750000000 ≤ (234970202916339329317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234970202916339329317 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P05AtanPositive.lo = N3.frac (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c614681fb419ccd1
  have hBridge10 : q11EdgeS003G026082P05AtanPositive.hi = N3.frac (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ddce23884ef9d34b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1457942630658 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 197676735711668765904118570101775928559227375055528689482150486243076081098490187590276818605082231866060287561388157025953465697836906144137862651317645503177601056768 rfl
  have hInt13 : (291343373362260162205798373101894364497155190636494683711010245282607559558464980003138616276331564218710367662716342632742438026465240808389704163189828030295136746193 : Int) * 1099511627776 < ((1457942630658 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22040707177368531068669003673275909319593880157508225346678771954306528237660347344596913289441199135337218864180220049555056277903001374021263876682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P05AtanPositive.lo) = N3.frac (1457942630658) 1099511627776 := root129_rdn_cert (1457942630658 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1457942630660 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197676737402741948876058571882649405487712220459667829189299127130905339562422237157117357352618643942718755153158482930150513294107313779840921428381535917718963748863 rfl
  have hInt17 : (291343373362459994057531070570677161043044263981598459666638812649242791713746473643316050725348104848894375997950859898902601428211076798368954820927496205859262350639 : Int) * 1099511627776 ≤ (1457942630660 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22040705486295348096729001892402432391109034753369085639530131066477269773728297777756374541904787058678751272409894145358008681632593738318205099618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G026082P05AtanPositive.hi) = N3.frac (1457942630660) 1099511627776 := root129_rup_cert (1457942630660 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P05AtanValue.lo = N3.frac (728971315329) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G026082P05AtanValue.hi = N3.frac (364485657665) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457942630658 : Int) * 549755813888 = (728971315329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P05AtanPositive.lo) = q11EdgeS003G026082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1457942630660 : Int) * 274877906944 = (364485657665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P05AtanPositive.hi) = q11EdgeS003G026082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P05 : EV := ⟨⟨((-413854682883 : Rat) / 1099511627776), ((-1616619855 : Rat) / 4294967296)⟩, ⟨((905367904061 : Rat) / 2199023255552), ((905367904063 : Rat) / 2199023255552)⟩, ⟨((728971315329 : Rat) / 549755813888), ((364485657665 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G026082P05AtU_exact : edge q11EdgeS003G026082P05U q11EdgeS003G026082Y = q11EdgeS003G026082P05 := by
  refine q11Edge082_exact q11EdgeS003G026082P05U q11EdgeS003G026082Y q11EdgeS003G026082P05LogArgument q11EdgeS003G026082P05AtanArgument q11EdgeS003G026082P05LogValue q11EdgeS003G026082P05AtanValue q11EdgeS003G026082P05
    q11EdgeS003G026082P05LogArgument_exact q11EdgeS003G026082P05AtanArgument_exact q11EdgeS003G026082P05LogValue_exact q11EdgeS003G026082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P05U = N3.frac (234970202916339329317) (160455079090578102500) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (160455079090578102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160455079090578102499 rfl
  have hInt18 : (0 : Int) * 160455079090578102500 ≤ (234970202916339329317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234970202916339329317 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P05LogValue.lo = N3.frac (905367904061) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G026082P05LogValue.hi = N3.frac (905367904063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (905367904061 : Int) * (2199023255552 : Int) = (905367904061 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) = N3.frac (905367904061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (905367904063 : Int) * (2199023255552 : Int) = (905367904063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) = N3.frac (905367904063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P05AtanValue.lo = N3.frac (728971315329) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G026082P05AtanValue.hi = N3.frac (364485657665) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((905367904061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1293655351491 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1293655351491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (234970202916339329317 : Int) * (-1293655351491 : Int) * (352844450391616702449272750080000 : Int) = (-303970460443648548334610835961647 : Int) * 160455079090578102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) - (1 : Rat))) = N3.frac (-303970460443648548334610835961647) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (728971315329 : Int) * (1102638907473802195153977344 : Int) = (534875902174544990581171875 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.lo) = N3.frac (534875902174544990581171875) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-303970460443648548334610835961647 : Int) * 1102638907473802195153977344 + (534875902174544990581171875 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (-132810171747794151348635835961647 : Int) * 352844450391616702449272750080000 * 1102638907473802195153977344 := rfl
  have hBridge57 : ((q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.lo)) = N3.frac (-132810171747794151348635835961647) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((905367904063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1293655351489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1293655351489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (160455079090578102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (234970202916339329317 : Int) * (-1293655351489 : Int) * (352844450391616702449272750080000 : Int) = (-303970460443178607928778157303013 : Int) * 160455079090578102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) - (1 : Rat))) = N3.frac (-303970460443178607928778157303013) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (364485657665 : Int) * (551319453736901097576988672 : Int) = (267437951087639365626171875 : Int) * 64182031636231241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.hi) = N3.frac (267437951087639365626171875) (551319453736901097576988672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-303970460443178607928778157303013 : Int) * 551319453736901097576988672 + (267437951087639365626171875 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (-132810171747089413928028157303013 : Int) * 352844450391616702449272750080000 * 551319453736901097576988672 := rfl
  have hBridge77 : ((q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.hi)) = N3.frac (-132810171747089413928028157303013) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-413854682883 : Int) * 352844450391616702449272750080000 ≤ (-132810171747794151348635835961647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221681267118849703094701604732928 rfl
  have hInt80 : (-132810171747794151348635835961647 : Int) * 1099511627776 < ((-413854682883 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131163183272766999354571145347071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.lo))) = N3.frac (-413854682883) 1099511627776 := root129_rdn_cert (-413854682883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-413854682880 : Int)-1) * 352844450391616702449272750080000 < (-132810171747089413928028157303013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290859354822624627235561681190911 rfl
  have hInt84 : (-132810171747089413928028157303013 : Int) * 1099511627776 ≤ (-413854682880 : Int) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61985095568992075213711068889088 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.hi))) = N3.frac (-413854682880) 1099511627776 := root129_rup_cert (-413854682880 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P05.g.lo = N3.frac (-413854682883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-413854682883 : Int) * 1099511627776 = (-413854682883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.lo))) = q11EdgeS003G026082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P05.g.hi = N3.frac (-1616619855) (4294967296) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-413854682880 : Int) * 4294967296 = (-1616619855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P05AtanValue.hi))) = q11EdgeS003G026082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P05.l.lo = N3.frac (905367904061) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (905367904061 : Int) * 2199023255552 = (905367904061 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.lo) = q11EdgeS003G026082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P05.l.hi = N3.frac (905367904063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (905367904063 : Int) * 2199023255552 = (905367904063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P05LogValue.hi) = q11EdgeS003G026082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P05.a.lo = N3.frac (728971315329) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (728971315329 : Int) * 549755813888 = (728971315329 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G026082P05AtanValue.lo = q11EdgeS003G026082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P05.a.hi = N3.frac (364485657665) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (364485657665 : Int) * 274877906944 = (364485657665 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G026082P05AtanValue.hi = q11EdgeS003G026082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P05_exact : edge (q11EdgeS003G026082X - pinnedEdge 5) q11EdgeS003G026082Y = q11EdgeS003G026082P05 := by
  rw [q11EdgeS003G026082P05U_exact]
  exact q11EdgeS003G026082P05AtU_exact

end Li2Lean.P0.Q11Data
end
