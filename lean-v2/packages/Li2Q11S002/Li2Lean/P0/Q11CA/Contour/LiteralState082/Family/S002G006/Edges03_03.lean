/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082P03U : Rat := ((555618071980273857711 : Rat) / 313879551109037851250)
def q11EdgeS002G006082P03LogArgument : Rat := ((310972224401984717875954489573605874159521 : Rat) / 98520372604411104596598830505217126562500)
def q11EdgeS002G006082P03AtanArgument : Rat := ((185206023993424619237 : Rat) / 15849228831250000000)
theorem q11EdgeS002G006082P03U_exact : q11EdgeS002G006082X - pinnedEdge 3 = q11EdgeS002G006082P03U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (20 : Int) * 1255518204436151405000) * (313879551109037851250 : Int) = (555618071980273857711 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 3) = N3.frac (555618071980273857711) (313879551109037851250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P03U = N3.frac (555618071980273857711) (313879551109037851250) := rfl
  have hInt9 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555618071980273857711 : Int) * 313879551109037851250 = (555618071980273857711 : Int) * 313879551109037851250 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 3) = q11EdgeS002G006082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P03LogArgument_exact : q11EdgeS002G006082P03U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P03LogArgument := by
  have hBridge1 : q11EdgeS002G006082P03U = N3.frac (555618071980273857711) (313879551109037851250) := rfl
  have hInt2 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555618071980273857711 : Int) * (555618071980273857711 : Int) * (98520372604411104596598830505217126562500 : Int) = (308711441911076781707165427073605874159521 : Int) * 313879551109037851250 * 313879551109037851250 := rfl
  have hBridge6 : (q11EdgeS002G006082P03U * q11EdgeS002G006082P03U) = N3.frac (308711441911076781707165427073605874159521) (98520372604411104596598830505217126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03U ^ 2) = (q11EdgeS002G006082P03U * q11EdgeS002G006082P03U) := pow_two q11EdgeS002G006082P03U
  have hBridge8 : (q11EdgeS002G006082P03U ^ 2) = N3.frac (308711441911076781707165427073605874159521) (98520372604411104596598830505217126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308711441911076781707165427073605874159521 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 98520372604411104596598830505217126562500) * (98520372604411104596598830505217126562500 : Int) = (310972224401984717875954489573605874159521 : Int) * 98520372604411104596598830505217126562500 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P03U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (310972224401984717875954489573605874159521) (98520372604411104596598830505217126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P03LogArgument = N3.frac (310972224401984717875954489573605874159521) (98520372604411104596598830505217126562500) := rfl
  have hInt23 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310972224401984717875954489573605874159521 : Int) * 98520372604411104596598830505217126562500 = (310972224401984717875954489573605874159521 : Int) * 98520372604411104596598830505217126562500 := rfl
  have hBridge26 : ((q11EdgeS002G006082P03U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P03AtanArgument_exact : q11EdgeS002G006082P03U / q11EdgeS002G006082Y = q11EdgeS002G006082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P03U = N3.frac (555618071980273857711) (313879551109037851250) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15849228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555618071980273857711 : Int) * 251103640887230281 * (15849228831250000000 : Int) = (185206023993424619237 : Int) * 313879551109037851250 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P03U / q11EdgeS002G006082Y) = N3.frac (185206023993424619237) (15849228831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P03AtanArgument = N3.frac (185206023993424619237) (15849228831250000000) := rfl
  have hInt10 : (15849228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15849228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185206023993424619237 : Int) * 15849228831250000000 = (185206023993424619237 : Int) * 15849228831250000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P03U / q11EdgeS002G006082Y) = q11EdgeS002G006082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P03LogK : Int := 2
def q11EdgeS002G006082P03LogDown : Rat := ((867631657307 : Rat) / 1099511627776)
def q11EdgeS002G006082P03LogUp : Rat := ((216907914327 : Rat) / 274877906944)
def q11EdgeS002G006082P03LogY : Rat := ((-231879970469 : Rat) / 1967143285083)
theorem q11EdgeS002G006082P03LogK_exact : logRed q11EdgeS002G006082P03LogArgument = q11EdgeS002G006082P03LogK := by
  have hBridge1 : q11EdgeS002G006082P03LogArgument = N3.frac (310972224401984717875954489573605874159521) (98520372604411104596598830505217126562500) := rfl
  have hInt2 : (98520372604411104596598830505217126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10866397855973079227776697364191767272881 : Int) * 310972224401984717875954489573605874159521 + (-34298976172950544003484627974114264276244 : Int) * 98520372604411104596598830505217126562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P03LogArgument.num = (310972224401984717875954489573605874159521 : Int) ∧ q11EdgeS002G006082P03LogArgument.den = (98520372604411104596598830505217126562500 : Nat) := N3.canonical hInt2 (10866397855973079227776697364191767272881) (-34298976172950544003484627974114264276244) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310972224401984717875954489573605874159521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310972224401984717875954489573605874159521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310972224401984717875954489573605874159521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98520372604411104596598830505217126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98520372604411104596598830505217126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98520372604411104596598830505217126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197040745208822209193197661010434253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310972224401984717875954489573605874159521 : Int) * 1 * (197040745208822209193197661010434253125000 : Int) = (310972224401984717875954489573605874159521 : Int) * 98520372604411104596598830505217126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P03LogArgument / pow2z (1 : Int)) = N3.frac (310972224401984717875954489573605874159521) (197040745208822209193197661010434253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (197040745208822209193197661010434253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197040745208822209193197661010434253124999 rfl
  have hInt41 : (4 : Int) * 197040745208822209193197661010434253125000 < (310972224401984717875954489573605874159521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144753692370665316855072824679080609978562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310972224401984717875954489573605874159521 : Int) - (Nat.log2 98520372604411104596598830505217126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G006082P03LogDown_exact : rdn (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK) = q11EdgeS002G006082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogArgument = N3.frac (310972224401984717875954489573605874159521) (98520372604411104596598830505217126562500) := rfl
  have hInt10 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310972224401984717875954489573605874159521 : Int) * 1 * (394081490417644418386395322020868506250000 : Int) = (310972224401984717875954489573605874159521 : Int) * 98520372604411104596598830505217126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK) = N3.frac (310972224401984717875954489573605874159521) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394081490417644418386395322020868506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867631657307 : Int) * 394081490417644418386395322020868506250000 ≤ (310972224401984717875954489573605874159521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276298997260570134132520345801362929705296 rfl
  have hInt18 : (310972224401984717875954489573605874159521 : Int) * 1099511627776 < ((867631657307 : Int)+1) * 394081490417644418386395322020868506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117782493157074284253874976219505576544703 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK)) = N3.frac (867631657307) 1099511627776 := root129_rdn_cert (867631657307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P03LogDown = N3.frac (867631657307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867631657307 : Int) * 1099511627776 = (867631657307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK)) = q11EdgeS002G006082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P03LogUp_exact : rup (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK) = q11EdgeS002G006082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogArgument = N3.frac (310972224401984717875954489573605874159521) (98520372604411104596598830505217126562500) := rfl
  have hInt10 : (98520372604411104596598830505217126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310972224401984717875954489573605874159521 : Int) * 1 * (394081490417644418386395322020868506250000 : Int) = (310972224401984717875954489573605874159521 : Int) * 98520372604411104596598830505217126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK) = N3.frac (310972224401984717875954489573605874159521) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394081490417644418386395322020868506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867631657308 : Int)-1) * 394081490417644418386395322020868506250000 < (310972224401984717875954489573605874159521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276298997260570134132520345801362929705295 rfl
  have hInt18 : (310972224401984717875954489573605874159521 : Int) * 1099511627776 ≤ (867631657308 : Int) * 394081490417644418386395322020868506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117782493157074284253874976219505576544704 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK)) = N3.frac (867631657308) 1099511627776 := root129_rup_cert (867631657308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P03LogUp = N3.frac (216907914327) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867631657308 : Int) * 274877906944 = (216907914327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P03LogArgument / pow2z q11EdgeS002G006082P03LogK)) = q11EdgeS002G006082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P03LogY_exact : logCoordinate q11EdgeS002G006082P03LogDown = q11EdgeS002G006082P03LogY := by
  have hBridge1 : q11EdgeS002G006082P03LogDown = N3.frac (867631657307) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((867631657307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-231879970469 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P03LogDown - (1 : Rat)) = N3.frac (-231879970469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((867631657307 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1967143285083 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P03LogDown + (1 : Rat)) = N3.frac (1967143285083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-231879970469 : Int) * 1099511627776 * (1967143285083 : Int) = (-231879970469 : Int) * 1099511627776 * (1967143285083 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P03LogDown - (1 : Rat)) / (q11EdgeS002G006082P03LogDown + (1 : Rat))) = N3.frac (-231879970469) (1967143285083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P03LogDown = ((q11EdgeS002G006082P03LogDown - (1 : Rat)) / (q11EdgeS002G006082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P03LogDown = N3.frac (-231879970469) (1967143285083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt23 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-231879970469 : Int) * 1967143285083 = (-231879970469 : Int) * 1967143285083 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P03LogDown = q11EdgeS002G006082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P03LogH0 : Rat := ((15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948 : Rat) / 15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565)
def q11EdgeS002G006082P03LogH1 : Rat := ((1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503 : Rat) / 4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085)
def q11EdgeS002G006082P03LogH2 : Rat := ((214596743932265082492863998999578736207323882802688908789683411190045288928 : Rat) / 1062325002750420010946003652258017245598452086451041177542956013445996561765)
def q11EdgeS002G006082P03LogH3 : Rat := ((55505559703901947417682946709944828290286396103405 : Rat) / 384338109281775862928193266715551380167287765050239)
def q11EdgeS002G006082P03LogH4 : Rat := ((1594447949291142441563164 : Rat) / 14188726581506169037828593)
def q11EdgeS002G006082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P03LogP1 : Rat := ((53768320704704312079961 : Rat) / 3869652704047137010316889)
def q11EdgeS002G006082P03LogP2 : Rat := ((2891032311403934411198584735131066990057761521 : Rat) / 14974212049939319334864672729177326500024198638321)
def q11EdgeS002G006082P03LogP3 : Rat := ((155445952487229330889186275574636202460953367005195640508387220980681 : Rat) / 57945000150022909687963835577710031578097386533693155138706691642508903369)
def q11EdgeS002G006082P03LogP4 : Rat := ((8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441 : Rat) / 224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041)
def q11EdgeS002G006082P03LogP5 : Rat := ((449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801 : Rat) / 867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449)
def q11EdgeS002G006082P03LogP6 : Rat := ((24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761 : Rat) / 3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161)
theorem q11EdgeS002G006082P03LogH6_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 6 0 = q11EdgeS002G006082P03LogH6 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P03LogH5_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 5 1 = q11EdgeS002G006082P03LogH5 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53768320704704312079961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3869652704047137010316889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH6)) = q11EdgeS002G006082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 5 0 q11EdgeS002G006082P03LogH6 q11EdgeS002G006082P03LogH5 q11EdgeS002G006082P03LogH6_exact hBridge32
theorem q11EdgeS002G006082P03LogH4_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 4 2 = q11EdgeS002G006082P03LogH4 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH4 = N3.frac (1594447949291142441563164) (14188726581506169037828593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42566179744518507113485779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53768320704704312079961 : Int) * (1 : Int) * (42566179744518507113485779 : Int) = (53768320704704312079961 : Int) * 3869652704047137010316889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH5) = N3.frac (53768320704704312079961) (42566179744518507113485779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42566179744518507113485779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14188726581506169037828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42566179744518507113485779 + (53768320704704312079961 : Int) * 9) * (14188726581506169037828593 : Int) = (1594447949291142441563164 : Int) * 9 * 42566179744518507113485779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH5)) = N3.frac (1594447949291142441563164) (14188726581506169037828593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14188726581506169037828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14188726581506169037828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1594447949291142441563164 : Int) * 14188726581506169037828593 = (1594447949291142441563164 : Int) * 14188726581506169037828593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH5)) = q11EdgeS002G006082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 4 1 q11EdgeS002G006082P03LogH5 q11EdgeS002G006082P03LogH4 q11EdgeS002G006082P03LogH5_exact hBridge32
theorem q11EdgeS002G006082P03LogH3_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 3 3 = q11EdgeS002G006082P03LogH3 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH3 = N3.frac (55505559703901947417682946709944828290286396103405) (384338109281775862928193266715551380167287765050239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P03LogH4 = N3.frac (1594447949291142441563164) (14188726581506169037828593) := rfl
  have hInt19 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14188726581506169037828593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54905444183110837561170466673650197166755395007177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53768320704704312079961 : Int) * (1594447949291142441563164 : Int) * (54905444183110837561170466673650197166755395007177 : Int) = (85730788684444265216068576613518731933000156604 : Int) * 3869652704047137010316889 * 14188726581506169037828593 := rfl
  have hBridge23 : ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH4) = N3.frac (85730788684444265216068576613518731933000156604) (54905444183110837561170466673650197166755395007177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54905444183110837561170466673650197166755395007177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384338109281775862928193266715551380167287765050239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54905444183110837561170466673650197166755395007177 + (85730788684444265216068576613518731933000156604 : Int) * 7) * (384338109281775862928193266715551380167287765050239 : Int) = (55505559703901947417682946709944828290286396103405 : Int) * 7 * 54905444183110837561170466673650197166755395007177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH4)) = N3.frac (55505559703901947417682946709944828290286396103405) (384338109281775862928193266715551380167287765050239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384338109281775862928193266715551380167287765050239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384338109281775862928193266715551380167287765050239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55505559703901947417682946709944828290286396103405 : Int) * 384338109281775862928193266715551380167287765050239 = (55505559703901947417682946709944828290286396103405 : Int) * 384338109281775862928193266715551380167287765050239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH4)) = q11EdgeS002G006082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 3 2 q11EdgeS002G006082P03LogH4 q11EdgeS002G006082P03LogH3 q11EdgeS002G006082P03LogH4_exact hBridge32
theorem q11EdgeS002G006082P03LogH2_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 2 4 = q11EdgeS002G006082P03LogH2 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH2 = N3.frac (214596743932265082492863998999578736207323882802688908789683411190045288928) (1062325002750420010946003652258017245598452086451041177542956013445996561765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P03LogH3 = N3.frac (55505559703901947417682946709944828290286396103405) (384338109281775862928193266715551380167287765050239) := rfl
  have hInt19 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384338109281775862928193266715551380167287765050239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212465000550084002189200730451603449119690417290208235508591202689199312353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53768320704704312079961 : Int) * (55505559703901947417682946709944828290286396103405 : Int) * (212465000550084002189200730451603449119690417290208235508591202689199312353 : Int) = (426348676436216060732653709595057417526693102496134656218441700169195315 : Int) * 3869652704047137010316889 * 384338109281775862928193266715551380167287765050239 := rfl
  have hBridge23 : ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH3) = N3.frac (426348676436216060732653709595057417526693102496134656218441700169195315) (212465000550084002189200730451603449119690417290208235508591202689199312353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212465000550084002189200730451603449119690417290208235508591202689199312353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1062325002750420010946003652258017245598452086451041177542956013445996561765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212465000550084002189200730451603449119690417290208235508591202689199312353 + (426348676436216060732653709595057417526693102496134656218441700169195315 : Int) * 5) * (1062325002750420010946003652258017245598452086451041177542956013445996561765 : Int) = (214596743932265082492863998999578736207323882802688908789683411190045288928 : Int) * 5 * 212465000550084002189200730451603449119690417290208235508591202689199312353 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH3)) = N3.frac (214596743932265082492863998999578736207323882802688908789683411190045288928) (1062325002750420010946003652258017245598452086451041177542956013445996561765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1062325002750420010946003652258017245598452086451041177542956013445996561765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1062325002750420010946003652258017245598452086451041177542956013445996561765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214596743932265082492863998999578736207323882802688908789683411190045288928 : Int) * 1062325002750420010946003652258017245598452086451041177542956013445996561765 = (214596743932265082492863998999578736207323882802688908789683411190045288928 : Int) * 1062325002750420010946003652258017245598452086451041177542956013445996561765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH3)) = q11EdgeS002G006082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 2 3 q11EdgeS002G006082P03LogH3 q11EdgeS002G006082P03LogH2 q11EdgeS002G006082P03LogH3_exact hBridge32
theorem q11EdgeS002G006082P03LogH1_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 1 5 = q11EdgeS002G006082P03LogH1 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH1 = N3.frac (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503) (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P03LogH2 = N3.frac (214596743932265082492863998999578736207323882802688908789683411190045288928) (1062325002750420010946003652258017245598452086451041177542956013445996561765) := rfl
  have hInt19 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1062325002750420010946003652258017245598452086451041177542956013445996561765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53768320704704312079961 : Int) * (214596743932265082492863998999578736207323882802688908789683411190045288928 : Int) * (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) = (11538506549935338087689119016013846939369696686994455625765854563008344725799002785014668883971808 : Int) * 3869652704047137010316889 * 1062325002750420010946003652258017245598452086451041177542956013445996561765 := rfl
  have hBridge23 : ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH2) = N3.frac (11538506549935338087689119016013846939369696686994455625765854563008344725799002785014668883971808) (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 + (11538506549935338087689119016013846939369696686994455625765854563008344725799002785014668883971808 : Int) * 3) * (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) = (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503 : Int) * 3 * 4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH2)) = N3.frac (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503) (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503 : Int) * 4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 = (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503 : Int) * 4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH2)) = q11EdgeS002G006082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 1 4 q11EdgeS002G006082P03LogH2 q11EdgeS002G006082P03LogH1 q11EdgeS002G006082P03LogH2_exact hBridge32
theorem q11EdgeS002G006082P03LogH0_exact : hsum (q11EdgeS002G006082P03LogY ^ 2) 0 6 = q11EdgeS002G006082P03LogH0 := by
  have hBridge1 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt2 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge6 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge8 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P03LogH0 = N3.frac (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948) (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P03LogH1 = N3.frac (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503) (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085) := rfl
  have hInt19 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53768320704704312079961 : Int) * (1381814779706617023790171890452964470463994045819011380698584284331008022710602044483938277921021503 : Int) * (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) = (74297860229765724007671978258541456859220210384974002854797622799980511763205804990613549555315988171963397249663736401383 : Int) * 3869652704047137010316889 * 4110828819470045057107448314310851870573873047396050775218455289303999033954409125096770827111149085 := rfl
  have hBridge23 : ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH1) = N3.frac (74297860229765724007671978258541456859220210384974002854797622799980511763205804990613549555315988171963397249663736401383) (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 + (74297860229765724007671978258541456859220210384974002854797622799980511763205804990613549555315988171963397249663736401383 : Int) * 1) * (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) = (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948 : Int) * 1 * 15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH1)) = N3.frac (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948) (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948 : Int) * 15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 = (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948 : Int) * 15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P03LogY ^ 2) * q11EdgeS002G006082P03LogH1)) = q11EdgeS002G006082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 0 5 q11EdgeS002G006082P03LogH1 q11EdgeS002G006082P03LogH0 q11EdgeS002G006082P03LogH1_exact hBridge32
theorem q11EdgeS002G006082P03LogP0_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P03LogP0 := by
  have hBridge1 : q11EdgeS002G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P03LogP1_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P03LogP1 := by
  have hBridge1 : q11EdgeS002G006082P03LogP1 = N3.frac (53768320704704312079961) (3869652704047137010316889) := rfl
  have hBridge2 : q11EdgeS002G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt4 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge8 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge10 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53768320704704312079961 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1 * 3869652704047137010316889 := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogP0 * (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53768320704704312079961 : Int) * 3869652704047137010316889 = (53768320704704312079961 : Int) * 3869652704047137010316889 := rfl
  have hBridge19 : (q11EdgeS002G006082P03LogP0 * (q11EdgeS002G006082P03LogY ^ 2)) = q11EdgeS002G006082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 0 q11EdgeS002G006082P03LogP0 q11EdgeS002G006082P03LogP1 q11EdgeS002G006082P03LogP0_exact hBridge19
theorem q11EdgeS002G006082P03LogP2_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P03LogP2 := by
  have hBridge1 : q11EdgeS002G006082P03LogP2 = N3.frac (2891032311403934411198584735131066990057761521) (14974212049939319334864672729177326500024198638321) := rfl
  have hBridge2 : q11EdgeS002G006082P03LogP1 = N3.frac (53768320704704312079961) (3869652704047137010316889) := rfl
  have hBridge3 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt4 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge8 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge10 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge9.trans hBridge8
  have hInt11 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14974212049939319334864672729177326500024198638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53768320704704312079961 : Int) * (53768320704704312079961 : Int) * (14974212049939319334864672729177326500024198638321 : Int) = (2891032311403934411198584735131066990057761521 : Int) * 3869652704047137010316889 * 3869652704047137010316889 := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogP1 * (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (2891032311403934411198584735131066990057761521) (14974212049939319334864672729177326500024198638321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14974212049939319334864672729177326500024198638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14974212049939319334864672729177326500024198638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2891032311403934411198584735131066990057761521 : Int) * 14974212049939319334864672729177326500024198638321 = (2891032311403934411198584735131066990057761521 : Int) * 14974212049939319334864672729177326500024198638321 := rfl
  have hBridge19 : (q11EdgeS002G006082P03LogP1 * (q11EdgeS002G006082P03LogY ^ 2)) = q11EdgeS002G006082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 1 q11EdgeS002G006082P03LogP1 q11EdgeS002G006082P03LogP2 q11EdgeS002G006082P03LogP1_exact hBridge19
theorem q11EdgeS002G006082P03LogP3_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P03LogP3 := by
  have hBridge1 : q11EdgeS002G006082P03LogP3 = N3.frac (155445952487229330889186275574636202460953367005195640508387220980681) (57945000150022909687963835577710031578097386533693155138706691642508903369) := rfl
  have hBridge2 : q11EdgeS002G006082P03LogP2 = N3.frac (2891032311403934411198584735131066990057761521) (14974212049939319334864672729177326500024198638321) := rfl
  have hBridge3 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt4 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge8 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge10 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge9.trans hBridge8
  have hInt11 : (14974212049939319334864672729177326500024198638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57945000150022909687963835577710031578097386533693155138706691642508903369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2891032311403934411198584735131066990057761521 : Int) * (53768320704704312079961 : Int) * (57945000150022909687963835577710031578097386533693155138706691642508903369 : Int) = (155445952487229330889186275574636202460953367005195640508387220980681 : Int) * 14974212049939319334864672729177326500024198638321 * 3869652704047137010316889 := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogP2 * (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (155445952487229330889186275574636202460953367005195640508387220980681) (57945000150022909687963835577710031578097386533693155138706691642508903369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57945000150022909687963835577710031578097386533693155138706691642508903369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57945000150022909687963835577710031578097386533693155138706691642508903369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155445952487229330889186275574636202460953367005195640508387220980681 : Int) * 57945000150022909687963835577710031578097386533693155138706691642508903369 = (155445952487229330889186275574636202460953367005195640508387220980681 : Int) * 57945000150022909687963835577710031578097386533693155138706691642508903369 := rfl
  have hBridge19 : (q11EdgeS002G006082P03LogP2 * (q11EdgeS002G006082P03LogY ^ 2)) = q11EdgeS002G006082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 2 q11EdgeS002G006082P03LogP2 q11EdgeS002G006082P03LogP3 q11EdgeS002G006082P03LogP2_exact hBridge19
theorem q11EdgeS002G006082P03LogP4_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P03LogP4 := by
  have hBridge1 : q11EdgeS002G006082P03LogP4 = N3.frac (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441) (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041) := rfl
  have hBridge2 : q11EdgeS002G006082P03LogP3 = N3.frac (155445952487229330889186275574636202460953367005195640508387220980681) (57945000150022909687963835577710031578097386533693155138706691642508903369) := rfl
  have hBridge3 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt4 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge8 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge10 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge9.trans hBridge8
  have hInt11 : (57945000150022909687963835577710031578097386533693155138706691642508903369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155445952487229330889186275574636202460953367005195640508387220980681 : Int) * (53768320704704312079961 : Int) * (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 : Int) = (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441 : Int) * 57945000150022909687963835577710031578097386533693155138706691642508903369 * 3869652704047137010316889 := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogP3 * (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441) (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441 : Int) * 224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 = (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441 : Int) * 224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 := rfl
  have hBridge19 : (q11EdgeS002G006082P03LogP3 * (q11EdgeS002G006082P03LogY ^ 2)) = q11EdgeS002G006082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 3 q11EdgeS002G006082P03LogP3 q11EdgeS002G006082P03LogP4 q11EdgeS002G006082P03LogP3_exact hBridge19
theorem q11EdgeS002G006082P03LogP5_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P03LogP5 := by
  have hBridge1 : q11EdgeS002G006082P03LogP5 = N3.frac (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801) (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449) := rfl
  have hBridge2 : q11EdgeS002G006082P03LogP4 = N3.frac (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441) (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041) := rfl
  have hBridge3 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt4 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge8 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge10 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge9.trans hBridge8
  have hInt11 : (224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8358067825581575589762900422020930313401961628975135605920113230564765227393919973308233441 : Int) * (53768320704704312079961 : Int) * (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 : Int) = (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801 : Int) * 224227026516547912205860817144228283849483984403420951375552106689309038215695043187096590569699041 * 3869652704047137010316889 := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogP4 * (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801) (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801 : Int) * 867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 = (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801 : Int) * 867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 := rfl
  have hBridge19 : (q11EdgeS002G006082P03LogP4 * (q11EdgeS002G006082P03LogY ^ 2)) = q11EdgeS002G006082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 4 q11EdgeS002G006082P03LogP4 q11EdgeS002G006082P03LogP5 q11EdgeS002G006082P03LogP4_exact hBridge19
theorem q11EdgeS002G006082P03LogP6_exact : (q11EdgeS002G006082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P03LogP6 := by
  have hBridge1 : q11EdgeS002G006082P03LogP6 = N3.frac (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761) (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161) := rfl
  have hBridge2 : q11EdgeS002G006082P03LogP5 = N3.frac (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801) (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449) := rfl
  have hBridge3 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hInt4 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge8 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge10 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge9.trans hBridge8
  have hInt11 : (867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (449399271317540779758680041280543778546497588245545721289762998708357416763607480220573674411271365960997246175801 : Int) * (53768320704704312079961 : Int) * (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 : Int) = (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761 : Int) * 867680719480208720875199778018741671338773917793505033049100756895995782891986017672477150826010784873022524881648769403449 * 3869652704047137010316889 := rfl
  have hBridge15 : (q11EdgeS002G006082P03LogP5 * (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761) (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761 : Int) * 3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 = (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761 : Int) * 3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 := rfl
  have hBridge19 : (q11EdgeS002G006082P03LogP5 * (q11EdgeS002G006082P03LogY ^ 2)) = q11EdgeS002G006082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03LogY ^ 2) 5 q11EdgeS002G006082P03LogP5 q11EdgeS002G006082P03LogP6 q11EdgeS002G006082P03LogP5_exact hBridge19
def q11EdgeS002G006082P03LogPositive : QI := ⟨((1263822911865 : Rat) / 1099511627776), ((1263822911871 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P03LogPositive_exact : logPos q11EdgeS002G006082P03LogArgument q11EdgeS002G006082P03LogK = q11EdgeS002G006082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P03LogArgument q11EdgeS002G006082P03LogK q11EdgeS002G006082P03LogDown q11EdgeS002G006082P03LogUp q11EdgeS002G006082P03LogY q11EdgeS002G006082P03LogH0 q11EdgeS002G006082P03LogP6 q11EdgeS002G006082P03LogPositive
    q11EdgeS002G006082P03LogDown_exact q11EdgeS002G006082P03LogUp_exact q11EdgeS002G006082P03LogY_exact q11EdgeS002G006082P03LogH0_exact q11EdgeS002G006082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03LogDown = N3.frac (867631657307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P03LogUp = N3.frac (216907914327) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082P03LogY = N3.frac (-231879970469) (1967143285083) := rfl
  have hBridge7 : q11EdgeS002G006082P03LogH0 = N3.frac (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948) (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565) := rfl
  have hBridge8 : q11EdgeS002G006082P03LogP6 = N3.frac (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761) (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (867631657307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867631657306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1967143285083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1967143285082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-231879970469 : Int) * 1 < (0 : Int) * 1967143285083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231879970468 rfl
  have hBridge16 : q11EdgeS002G006082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082P03LogY) = N3.frac (231879970469) (1967143285083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-231879970469) (1967143285083))
  have hInt18 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-231879970469 : Int) * (15981777717366925606719667908602138764736742036599232942088311499226569864782949462319361314698847044177376353413224508797948 : Int) * (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) = (-3705854145145164938123476502608150927837395882005901051799489657630730136586035644417332929899309668232197967227357406454135212927797612 : Int) * 1967143285083 * 15907479857137159882711995930343597307877521826214258939233513876426589353019743657328747765143531056005412956163560772396565 := rfl
  have hBridge22 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0) = N3.frac (-3705854145145164938123476502608150927837395882005901051799489657630730136586035644417332929899309668232197967227357406454135212927797612) (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3705854145145164938123476502608150927837395882005901051799489657630730136586035644417332929899309668232197967227357406454135212927797612 : Int) * (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) = (-7411708290290329876246953005216301855674791764011802103598979315261460273172071288834665859798619336464395934454714812908270425855595224 : Int) * 1 * 31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) = N3.frac (-7411708290290329876246953005216301855674791764011802103598979315261460273172071288834665859798619336464395934454714812908270425855595224) (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6604925621669877949364905977926291505760729888114390356391485424569851645687913997294827025601780208473645285819956838466651495893896255464765425125635121548363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231879970469 : Int) * (24163444144661958602177555102791510467918234431338244927531867878458816326799652521107719298048847609052292025943697318139775555375223761 : Int) * (6604925621669877949364905977926291505760729888114390356391485424569851645687913997294827025601780208473645285819956838466651495893896255464765425125635121548363 : Int) = (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * 1967143285083 * 3357623042386155026245002336343768833211454179840203993815706461404588537327281245146645574551834756554524700535950683593527651523174866434979550161 := rfl
  have hBridge32 : ((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) = N3.frac (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909) (6604925621669877949364905977926291505760729888114390356391485424569851645687913997294827025601780208473645285819956838466651495893896255464765425125635121548363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1967143285083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-231879970469 : Int) * (-231879970469 : Int) * (3869652704047137010316889 : Int) = (53768320704704312079961 : Int) * 1967143285083 * 1967143285083 := rfl
  have hBridge37 : (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) = N3.frac (53768320704704312079961) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082P03LogY ^ 2) = (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogY) := pow_two q11EdgeS002G006082P03LogY
  have hBridge39 : (q11EdgeS002G006082P03LogY ^ 2) = N3.frac (53768320704704312079961) (3869652704047137010316889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3869652704047137010316889 - (53768320704704312079961 : Int) * 1) * (3869652704047137010316889 : Int) = (3815884383342432698236928 : Int) * 1 * 3869652704047137010316889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2)) = N3.frac (3815884383342432698236928) (3869652704047137010316889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6604925621669877949364905977926291505760729888114390356391485424569851645687913997294827025601780208473645285819956838466651495893896255464765425125635121548363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3869652704047137010316889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6513151039758369407153830800855331059756230921532849809905707001082870022475094219810717830489080124224948566304752627662575217064786983731133713115993683787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3815884383342432698236928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * 3869652704047137010316889 * (6513151039758369407153830800855331059756230921532849809905707001082870022475094219810717830489080124224948566304752627662575217064786983731133713115993683787776 : Int) = (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * 6604925621669877949364905977926291505760729888114390356391485424569851645687913997294827025601780208473645285819956838466651495893896255464765425125635121548363 * (3815884383342432698236928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))) = N3.frac (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909) (6513151039758369407153830800855331059756230921532849809905707001082870022475094219810717830489080124224948566304752627662575217064786983731133713115993683787776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6513151039758369407153830800855331059756230921532849809905707001082870022475094219810717830489080124224948566304752627662575217064786983731133713115993683787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * (3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 : Int) = (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * 1 * 6513151039758369407153830800855331059756230921532849809905707001082870022475094219810717830489080124224948566304752627662575217064786983731133713115993683787776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2)))) = N3.frac (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909) (3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G006082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G006082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G006082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((216907914327 : Int) * 1099511627776 - (867631657307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082P03LogUp - q11EdgeS002G006082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867631657307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (867631657307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (867631657307 : Int) = (1 : Int) * 1099511627776 * (867631657307 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082P03LogUp - q11EdgeS002G006082P03LogDown) / q11EdgeS002G006082P03LogDown) = N3.frac (1) (867631657307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7411708290290329876246953005216301855674791764011802103598979315261460273172071288834665859798619336464395934454714812908270425855595224 : Int) * 3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 - (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * 31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895) * (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) = (-42423332878520933397925440088718776705085478691938069044266419755938303917196580336802925475465450759644965276667776027594139601968815163053295100406345317112803 : Int) * 31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 * 3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) = N3.frac (-42423332878520933397925440088718776705085478691938069044266419755938303917196580336802925475465450759644965276667776027594139601968815163053295100406345317112803) (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42423332878520933397925440088718776705085478691938069044266419755938303917196580336802925475465450759644965276667776027594139601968815163053295100406345317112803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840) * (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 : Int) = (19634069682007457462625535859495128223182493478200697510103570290422210056432587049017820468257865677072650797569622988003155646263046694038797976210867525549946651872674359181 : Int) * 179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogK : Rat) * L2.lo)) = N3.frac (19634069682007457462625535859495128223182493478200697510103570290422210056432587049017820468257865677072650797569622988003155646263046694038797976210867525549946651872674359181) (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7411708290290329876246953005216301855674791764011802103598979315261460273172071288834665859798619336464395934454714812908270425855595224 : Int) * 3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 + (5603018714693545924660631996329915706764784571845331241946378568713440011090998479873919349999508192906526732052588715986925653794694959914947113909 : Int) * 31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895) * (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) = (-42423332877904601339309150037006107185489187964193942741363433319324202274638101935582915642679319631145019375448058087068354843210253341135878654815701134582813 : Int) * 31292292183560444215390674653587830849153863239432150755140213360923266692988690124236225927219140242516920098017597210470891740924939895 * 3256575519879184703576915400427665529878115460766424904952853500541435011237547109905358915244540062112474283152376313831287608532393491865566856557996841893888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) = N3.frac (-42423332877904601339309150037006107185489187964193942741363433319324202274638101935582915642679319631145019375448058087068354843210253341135878654815701134582813) (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867631657307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42423332877904601339309150037006107185489187964193942741363433319324202274638101935582915642679319631145019375448058087068354843210253341135878654815701134582813 : Int) * 867631657307 + (1 : Int) * 179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840) * (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) = (-42423332877698163904615617564566808122448364879300714066467431724284045213088593827071879487930177460517117704689380049747194096532790338838694723976982659441693 : Int) * 179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 * 867631657307 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogUp - q11EdgeS002G006082P03LogDown) / q11EdgeS002G006082P03LogDown)) = N3.frac (-42423332877698163904615617564566808122448364879300714066467431724284045213088593827071879487930177460517117704689380049747194096532790338838694723976982659441693) (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42423332877698163904615617564566808122448364879300714066467431724284045213088593827071879487930177460517117704689380049747194096532790338838694723976982659441693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840) * (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 : Int) = (19634069682085922876068914864101249181513656360689367686236304658969512821673523365964861392212963207553744876840490849243477537721823761102705791511611195229237647873095850099 : Int) * 179111653593355158696730347023521604143296350342153369772406942529778925618065091044794740338449703416186085573380697260720818469281642052606177110689826304163840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogUp - q11EdgeS002G006082P03LogDown) / q11EdgeS002G006082P03LogDown)) + ((q11EdgeS002G006082P03LogK : Rat) * L2.hi)) = N3.frac (19634069682085922876068914864101249181513656360689367686236304658969512821673523365964861392212963207553744876840490849243477537721823761102705791511611195229237647873095850099) (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263822911865 : Int) * 17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 ≤ (19634069682007457462625535859495128223182493478200697510103570290422210056432587049017820468257865677072650797569622988003155646263046694038797976210867525549946651872674359181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4563028529807281093687466570781016753332678379952637031251111868778467191285807649100206742072091047185758998741755960582127699048001382483022102686188630485383357479000211456 rfl
  have hInt115 : (19634069682007457462625535859495128223182493478200697510103570290422210056432587049017820468257865677072650797569622988003155646263046694038797976210867525549946651872674359181 : Int) * 1099511627776 < ((1263822911865 : Int)+1) * 17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12518389850296322145060163264683613768755978078153725289878395437299387500988771498695922516889558219647173051331934192608563149234015567419147803042134953514616642520999788543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogK : Rat) * L2.lo))) = N3.frac (1263822911865) 1099511627776 := root129_rdn_cert (1263822911865 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263822911871 : Int)-1) * 17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 < (19634069682085922876068914864101249181513656360689367686236304658969512821673523365964861392212963207553744876840490849243477537721823761102705791511611195229237647873095850099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5429571088535747464127974021303833534999347326708215624867935202757076406708132994475878119369372205529000076923326398675837667374315653900803806449469600489122418821980749823 rfl
  have hInt119 : (19634069682085922876068914864101249181513656360689367686236304658969512821673523365964861392212963207553744876840490849243477537721823761102705791511611195229237647873095850099 : Int) * 1099511627776 ≤ (1263822911871 : Int) * 17081418380103603238747629835464630522088656458106362321129507306077854692274579147796129258961649266832932050073690153190690848282016949902169905728323584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11651847291567855774619655814160796987089309131398146696261572103320778285566446153320251139592277061303931973150363754514853180907701296001366099278853983510877581178019250176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogUp - q11EdgeS002G006082P03LogDown) / q11EdgeS002G006082P03LogDown)) + ((q11EdgeS002G006082P03LogK : Rat) * L2.hi))) = N3.frac (1263822911871) 1099511627776 := root129_rup_cert (1263822911871 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082P03LogPositive.lo = N3.frac (1263822911865) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082P03LogPositive.hi = N3.frac (1263822911871) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263822911865 : Int) * 1099511627776 = (1263822911865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogK : Rat) * L2.lo))) = q11EdgeS002G006082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263822911871 : Int) * 1099511627776 = (1263822911871 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082P03LogY * q11EdgeS002G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P03LogY) * q11EdgeS002G006082P03LogP6) / ((1 : Rat) - (q11EdgeS002G006082P03LogY ^ 2))))) + ((q11EdgeS002G006082P03LogUp - q11EdgeS002G006082P03LogDown) / q11EdgeS002G006082P03LogDown)) + ((q11EdgeS002G006082P03LogK : Rat) * L2.hi))) = q11EdgeS002G006082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082P03LogValue : QI := ⟨((1263822911865 : Rat) / 1099511627776), ((1263822911871 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P03LogValue_exact : logI q11EdgeS002G006082P03LogArgument = q11EdgeS002G006082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P03LogArgument q11EdgeS002G006082P03LogK q11EdgeS002G006082P03LogPositive q11EdgeS002G006082P03LogValue q11EdgeS002G006082P03LogK_exact q11EdgeS002G006082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03LogArgument = N3.frac (310972224401984717875954489573605874159521) (98520372604411104596598830505217126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98520372604411104596598830505217126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98520372604411104596598830505217126562499 rfl
  have hInt7 : (0 : Int) * 98520372604411104596598830505217126562500 < (310972224401984717875954489573605874159521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310972224401984717875954489573605874159520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P03LogPositive.lo = N3.frac (1263822911865) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082P03LogPositive.hi = N3.frac (1263822911871) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082P03LogValue.lo = N3.frac (1263822911865) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082P03LogValue.hi = N3.frac (1263822911871) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1263822911865 : Int) * 1099511627776 = (1263822911865 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082P03LogPositive.lo = q11EdgeS002G006082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1263822911871 : Int) * 1099511627776 = (1263822911871 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082P03LogPositive.hi = q11EdgeS002G006082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P03AtanMagnitude : Rat := ((185206023993424619237 : Rat) / 15849228831250000000)
def q11EdgeS002G006082P03AtanReduced : Rat := ((15849228831250000000 : Rat) / 185206023993424619237)
def q11EdgeS002G006082P03AtanRatio : Rat := ((15849228831250000000 : Rat) / 185206023993424619237)
def q11EdgeS002G006082P03AtanDown : Rat := ((94092033377 : Rat) / 1099511627776)
def q11EdgeS002G006082P03AtanUp : Rat := ((47046016689 : Rat) / 549755813888)
def q11EdgeS002G006082P03AtanIndex : Nat := 0
theorem q11EdgeS002G006082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P03AtanArgument = q11EdgeS002G006082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P03AtanArgument = N3.frac (185206023993424619237) (15849228831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15849228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15849228831249999999 rfl
  have hInt5 : (0 : Int) * 15849228831250000000 ≤ (185206023993424619237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185206023993424619237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P03AtanMagnitude = N3.frac (185206023993424619237) (15849228831250000000) := rfl
  have hInt8 : (15849228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15849228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185206023993424619237 : Int) * 15849228831250000000 = (185206023993424619237 : Int) * 15849228831250000000 := rfl
  have hBridge11 : q11EdgeS002G006082P03AtanArgument = q11EdgeS002G006082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P03AtanMagnitude = q11EdgeS002G006082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P03AtanMagnitude = N3.frac (185206023993424619237) (15849228831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15849228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15849228831249999999 rfl
  have hInt5 : (1 : Int) * 15849228831250000000 < (185206023993424619237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169356795162174619236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15849228831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15849228831250000000 * (185206023993424619237 : Int) = (15849228831250000000 : Int) * 1 * (185206023993424619237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P03AtanMagnitude) = N3.frac (15849228831250000000) (185206023993424619237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P03AtanReduced = N3.frac (15849228831250000000) (185206023993424619237) := rfl
  have hInt14 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15849228831250000000 : Int) * 185206023993424619237 = (15849228831250000000 : Int) * 185206023993424619237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P03AtanMagnitude) = q11EdgeS002G006082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P03AtanIndex_exact : atIdx q11EdgeS002G006082P03AtanReduced = q11EdgeS002G006082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P03AtanReduced = N3.frac (15849228831250000000) (185206023993424619237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (185206023993424619237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185206023993424619236 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15849228831250000000 : Int) * 8 < (1 : Int) * 185206023993424619237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58412193343424619236 rfl
  have hBridge13 : q11EdgeS002G006082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P03AtanIndex]
theorem q11EdgeS002G006082P03AtanRatio_exact : (q11EdgeS002G006082P03AtanReduced - (q11EdgeS002G006082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P03AtanReduced * ((q11EdgeS002G006082P03AtanIndex : Rat) / 4)) = q11EdgeS002G006082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P03AtanReduced = N3.frac (15849228831250000000) (185206023993424619237) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15849228831250000000 : Int) * 1 - (0 : Int) * 185206023993424619237) * (185206023993424619237 : Int) = (15849228831250000000 : Int) * 185206023993424619237 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P03AtanReduced - ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (15849228831250000000) (185206023993424619237) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15849228831250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 185206023993424619237 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P03AtanReduced * ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P03AtanReduced * ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15849228831250000000 : Int) * 1 * (185206023993424619237 : Int) = (15849228831250000000 : Int) * 185206023993424619237 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P03AtanReduced - ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P03AtanReduced * ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15849228831250000000) (185206023993424619237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P03AtanRatio = N3.frac (15849228831250000000) (185206023993424619237) := rfl
  have hInt35 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (185206023993424619237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15849228831250000000 : Int) * 185206023993424619237 = (15849228831250000000 : Int) * 185206023993424619237 := rfl
  have hBridge38 : ((q11EdgeS002G006082P03AtanReduced - ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P03AtanReduced * ((q11EdgeS002G006082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P03AtanDown_exact : rdn q11EdgeS002G006082P03AtanRatio = q11EdgeS002G006082P03AtanDown := by
  have hBridge1 : q11EdgeS002G006082P03AtanRatio = N3.frac (15849228831250000000) (185206023993424619237) := rfl
  have hInt2 : 0 < (185206023993424619237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94092033377 : Int) * 185206023993424619237 ≤ (15849228831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31225415018679726651 rfl
  have hInt4 : (15849228831250000000 : Int) * 1099511627776 < ((94092033377 : Int)+1) * 185206023993424619237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153980608974744892585 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P03AtanRatio) = N3.frac (94092033377) 1099511627776 := root129_rdn_cert (94092033377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94092033377 : Int) * 1099511627776 = (94092033377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P03AtanRatio) = q11EdgeS002G006082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P03AtanUp_exact : rup q11EdgeS002G006082P03AtanRatio = q11EdgeS002G006082P03AtanUp := by
  have hBridge1 : q11EdgeS002G006082P03AtanRatio = N3.frac (15849228831250000000) (185206023993424619237) := rfl
  have hInt2 : 0 < (185206023993424619237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94092033378 : Int)-1) * 185206023993424619237 < (15849228831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31225415018679726650 rfl
  have hInt4 : (15849228831250000000 : Int) * 1099511627776 ≤ (94092033378 : Int) * 185206023993424619237 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153980608974744892586 rfl
  have hBridge5 : (rup q11EdgeS002G006082P03AtanRatio) = N3.frac (94092033378) 1099511627776 := root129_rup_cert (94092033378 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P03AtanUp = N3.frac (47046016689) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94092033378 : Int) * 549755813888 = (47046016689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P03AtanRatio) = q11EdgeS002G006082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P03AtanH0 : Rat := ((8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082P03AtanH1 : Rat := ((2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082P03AtanH2 : Rat := ((1218056410294040744777186426755979900635493579489371648614799584783712529413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082P03AtanH3 : Rat := ((143869469417709919748506885765683310906546995204799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082P03AtanH4 : Rat := ((13218504219055754583550775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P03AtanP1 : Rat := ((8853310745018482024129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082P03AtanP2 : Rat := ((78381111147859709230621591517425904938208641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082P03AtanP3 : Rat := ((693932333531834289071530393242934891210884569716185177356998298689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082P03AtanP4 : Rat := ((6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082P03AtanP5 : Rat := ((54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082P03AtanP6 : Rat := ((481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082P03AtanH6_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 6 0 = q11EdgeS002G006082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P03AtanH5_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 5 1 = q11EdgeS002G006082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8853310745018482024129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH6)) = q11EdgeS002G006082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P03AtanDown ^ 2) 5 0 q11EdgeS002G006082P03AtanH6 q11EdgeS002G006082P03AtanH5 q11EdgeS002G006082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e6919208b21d69d : q11EdgeS002G006082P03AtanH4 = N3.frac (13218504219055754583550775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanH4_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 4 2 = q11EdgeS002G006082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH4 = N3.frac (13218504219055754583550775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e6919208b21d69d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8853310745018482024129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8853310745018482024129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH5) = N3.frac (-8853310745018482024129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8853310745018482024129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218504219055754583550775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH5)) = N3.frac (13218504219055754583550775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13218504219055754583550775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218504219055754583550775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH5)) = q11EdgeS002G006082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P03AtanDown ^ 2) 4 1 q11EdgeS002G006082P03AtanH5 q11EdgeS002G006082P03AtanH4 q11EdgeS002G006082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24c2a29b8416028c : q11EdgeS002G006082P03AtanH3 = N3.frac (143869469417709919748506885765683310906546995204799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanH3_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 3 3 = q11EdgeS002G006082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH3 = N3.frac (143869469417709919748506885765683310906546995204799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24c2a29b8416028c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P03AtanH4 = N3.frac (13218504219055754583550775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e6919208b21d69d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8853310745018482024129 : Int) * (13218504219055754583550775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-117027525435638450522558953318386862770046649975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH4) = N3.frac (-117027525435638450522558953318386862770046649975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-117027525435638450522558953318386862770046649975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143869469417709919748506885765683310906546995204799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH4)) = N3.frac (143869469417709919748506885765683310906546995204799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143869469417709919748506885765683310906546995204799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143869469417709919748506885765683310906546995204799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH4)) = q11EdgeS002G006082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P03AtanDown ^ 2) 3 2 q11EdgeS002G006082P03AtanH4 q11EdgeS002G006082P03AtanH3 q11EdgeS002G006082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2edfa135a7a2d400 : q11EdgeS002G006082P03AtanH2 = N3.frac (1218056410294040744777186426755979900635493579489371648614799584783712529413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanH2_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 2 4 = q11EdgeS002G006082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH2 = N3.frac (1218056410294040744777186426755979900635493579489371648614799584783712529413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2edfa135a7a2d400
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P03AtanH3 = N3.frac (143869469417709919748506885765683310906546995204799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24c2a29b8416028c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8853310745018482024129 : Int) * (143869469417709919748506885765683310906546995204799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1273721119475919124807748251772526166590552209086457872694702542414595071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH3) = N3.frac (-1273721119475919124807748251772526166590552209086457872694702542414595071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1273721119475919124807748251772526166590552209086457872694702542414595071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218056410294040744777186426755979900635493579489371648614799584783712529413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH3)) = N3.frac (1218056410294040744777186426755979900635493579489371648614799584783712529413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218056410294040744777186426755979900635493579489371648614799584783712529413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218056410294040744777186426755979900635493579489371648614799584783712529413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH3)) = q11EdgeS002G006082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P03AtanDown ^ 2) 2 3 q11EdgeS002G006082P03AtanH3 q11EdgeS002G006082P03AtanH2 q11EdgeS002G006082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb2717e70f15a8ca : q11EdgeS002G006082P03AtanH1 = N3.frac (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanH1_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 1 5 = q11EdgeS002G006082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH1 = N3.frac (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb2717e70f15a8ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P03AtanH2 = N3.frac (1218056410294040744777186426755979900635493579489371648614799584783712529413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2edfa135a7a2d400
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8853310745018482024129 : Int) * (1218056410294040744777186426755979900635493579489371648614799584783712529413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10783831905294871683169204807896753437568282947390349844749716676295927872995713198899810688206277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH2) = N3.frac (-10783831905294871683169204807896753437568282947390349844749716676295927872995713198899810688206277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10783831905294871683169204807896753437568282947390349844749716676295927872995713198899810688206277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH2)) = N3.frac (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH2)) = q11EdgeS002G006082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P03AtanDown ^ 2) 1 4 q11EdgeS002G006082P03AtanH2 q11EdgeS002G006082P03AtanH1 q11EdgeS002G006082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_20193adf7fff5cbf : q11EdgeS002G006082P03AtanH0 = N3.frac (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanH0_exact : hsum (-q11EdgeS002G006082P03AtanDown ^ 2) 0 6 = q11EdgeS002G006082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge8 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (-8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P03AtanH0 = N3.frac (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20193adf7fff5cbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P03AtanH1 = N3.frac (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb2717e70f15a8ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8853310745018482024129 : Int) * (2456281194583356273483080865817935938928555440374543599444083340358367855403644122077621399723539003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21746220692791660942496816939798153285273148970940407505485395599472518344190479092356525395913115505007104436782718603387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH1) = N3.frac (-21746220692791660942496816939798153285273148970940407505485395599472518344190479092356525395913115505007104436782718603387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21746220692791660942496816939798153285273148970940407505485395599472518344190479092356525395913115505007104436782718603387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH1)) = N3.frac (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P03AtanDown ^ 2)) * q11EdgeS002G006082P03AtanH1)) = q11EdgeS002G006082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P03AtanDown ^ 2) 0 5 q11EdgeS002G006082P03AtanH1 q11EdgeS002G006082P03AtanH0 q11EdgeS002G006082P03AtanH1_exact hBridge33
theorem q11EdgeS002G006082P03AtanP0_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_426720419bc33d98 : q11EdgeS002G006082P03AtanP1 = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanP1_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP1 = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_426720419bc33d98
  have hBridge2 : q11EdgeS002G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge10 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8853310745018482024129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03AtanP0 * (q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8853310745018482024129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8853310745018482024129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P03AtanP0 * (q11EdgeS002G006082P03AtanDown ^ 2)) = q11EdgeS002G006082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03AtanDown ^ 2) 0 q11EdgeS002G006082P03AtanP0 q11EdgeS002G006082P03AtanP1 q11EdgeS002G006082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_34a63e3c3e2cb64c : q11EdgeS002G006082P03AtanP2 = N3.frac (78381111147859709230621591517425904938208641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanP2_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP2 = N3.frac (78381111147859709230621591517425904938208641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34a63e3c3e2cb64c
  have hBridge2 : q11EdgeS002G006082P03AtanP1 = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_426720419bc33d98
  have hBridge3 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge10 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8853310745018482024129 : Int) * (8853310745018482024129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78381111147859709230621591517425904938208641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03AtanP1 * (q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (78381111147859709230621591517425904938208641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78381111147859709230621591517425904938208641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78381111147859709230621591517425904938208641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P03AtanP1 * (q11EdgeS002G006082P03AtanDown ^ 2)) = q11EdgeS002G006082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03AtanDown ^ 2) 1 q11EdgeS002G006082P03AtanP1 q11EdgeS002G006082P03AtanP2 q11EdgeS002G006082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_346ebc365cd215ec : q11EdgeS002G006082P03AtanP3 = N3.frac (693932333531834289071530393242934891210884569716185177356998298689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanP3_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP3 = N3.frac (693932333531834289071530393242934891210884569716185177356998298689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_346ebc365cd215ec
  have hBridge2 : q11EdgeS002G006082P03AtanP2 = N3.frac (78381111147859709230621591517425904938208641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34a63e3c3e2cb64c
  have hBridge3 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge10 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78381111147859709230621591517425904938208641 : Int) * (8853310745018482024129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (693932333531834289071530393242934891210884569716185177356998298689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03AtanP2 * (q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (693932333531834289071530393242934891210884569716185177356998298689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (693932333531834289071530393242934891210884569716185177356998298689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (693932333531834289071530393242934891210884569716185177356998298689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P03AtanP2 * (q11EdgeS002G006082P03AtanDown ^ 2)) = q11EdgeS002G006082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03AtanDown ^ 2) 2 q11EdgeS002G006082P03AtanP2 q11EdgeS002G006082P03AtanP3 q11EdgeS002G006082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_279ff9a3638b75cd : q11EdgeS002G006082P03AtanP4 = N3.frac (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanP4_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP4 = N3.frac (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_279ff9a3638b75cd
  have hBridge2 : q11EdgeS002G006082P03AtanP3 = N3.frac (693932333531834289071530393242934891210884569716185177356998298689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_346ebc365cd215ec
  have hBridge3 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge10 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (693932333531834289071530393242934891210884569716185177356998298689 : Int) * (8853310745018482024129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03AtanP3 * (q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P03AtanP3 * (q11EdgeS002G006082P03AtanDown ^ 2)) = q11EdgeS002G006082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03AtanDown ^ 2) 3 q11EdgeS002G006082P03AtanP3 q11EdgeS002G006082P03AtanP4 q11EdgeS002G006082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a79f72101a537b2 : q11EdgeS002G006082P03AtanP5 = N3.frac (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanP5_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP5 = N3.frac (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a79f72101a537b2
  have hBridge2 : q11EdgeS002G006082P03AtanP4 = N3.frac (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_279ff9a3638b75cd
  have hBridge3 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge10 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6143598584773137585128644741212000453427603203241139389749372055859787300308382047066881 : Int) * (8853310745018482024129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03AtanP4 * (q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P03AtanP4 * (q11EdgeS002G006082P03AtanDown ^ 2)) = q11EdgeS002G006082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03AtanDown ^ 2) 4 q11EdgeS002G006082P03AtanP4 q11EdgeS002G006082P03AtanP5 q11EdgeS002G006082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8464454412be7dc9 : q11EdgeS002G006082P03AtanP6 = N3.frac (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanP6_exact : (q11EdgeS002G006082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P03AtanP6 = N3.frac (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8464454412be7dc9
  have hBridge2 : q11EdgeS002G006082P03AtanP5 = N3.frac (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a79f72101a537b2
  have hBridge3 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94092033377 : Int) * (94092033377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8853310745018482024129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P03AtanDown ^ 2) = (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanDown) := pow_two q11EdgeS002G006082P03AtanDown
  have hBridge10 : (q11EdgeS002G006082P03AtanDown ^ 2) = N3.frac (8853310745018482024129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54391187363652358507065450075499332340951620671935806088467798908352995348833739515587420577071185508318771649 : Int) * (8853310745018482024129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P03AtanP5 * (q11EdgeS002G006082P03AtanDown ^ 2)) = N3.frac (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P03AtanP5 * (q11EdgeS002G006082P03AtanDown ^ 2)) = q11EdgeS002G006082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P03AtanDown ^ 2) 5 q11EdgeS002G006082P03AtanP5 q11EdgeS002G006082P03AtanP6 q11EdgeS002G006082P03AtanP5_exact hBridge19
def q11EdgeS002G006082P03AtanSeries : QI := ⟨((13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Rat) / (45045 * 2 ^ 520)), ((13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082P03AtanShifted : QI := ⟨((13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Rat) / (45045 * 2 ^ 520)), ((13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082P03AtanPositive : QI := ⟨((4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082P03AtanValue : QI := ⟨((102077842279 : Rat) / 68719476736), ((816622738233 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f4259e3b0e629cb8 : q11EdgeS002G006082P03AtanSeries.lo = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a77c8b1185eba19e : q11EdgeS002G006082P03AtanSeries.hi = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanSeries_exact : atser q11EdgeS002G006082P03AtanRatio = q11EdgeS002G006082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P03AtanRatio q11EdgeS002G006082P03AtanDown q11EdgeS002G006082P03AtanUp q11EdgeS002G006082P03AtanH0 q11EdgeS002G006082P03AtanP6 q11EdgeS002G006082P03AtanSeries
    q11EdgeS002G006082P03AtanDown_exact q11EdgeS002G006082P03AtanUp_exact q11EdgeS002G006082P03AtanH0_exact q11EdgeS002G006082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03AtanDown = N3.frac (94092033377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P03AtanUp = N3.frac (47046016689) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082P03AtanH0 = N3.frac (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_20193adf7fff5cbf
  have hBridge7 : q11EdgeS002G006082P03AtanP6 = N3.frac (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8464454412be7dc9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94092033377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94092033377 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (94092033377 : Int) * (8925749606878346602215263114050637991267157423182319064452749274813871491944164260299364623719764470420397386448787345944453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (839841929925142017274213079066089587542453610785984078968751499005199341882599090200458332186933124445374760107342866455780717264007781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanH0) = N3.frac (839841929925142017274213079066089587542453610785984078968751499005199341882599090200458332186933124445374760107342866455780717264007781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94092033377 : Int) * (481542083520936907252454690359174642319750610352062249901348757423086970942828469191567775527554814769401168680008451172840459118721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) = N3.frac (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) / (13 : Rat)) = N3.frac (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((839841929925142017274213079066089587542453610785984078968751499005199341882599090200458332186933124445374760107342866455780717264007781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanH0) - ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) / (13 : Rat))) = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((839841929925142017274213079066089587542453610785984078968751499005199341882599090200458332186933124445374760107342866455780717264007781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45309273795082117155509120090455660563322011135562362938499422240770575780326445481958811341896331414479547321742162220396979275294700337550817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13198985715259452561208640234030122537015127890829561216756072162731508577596570833631085100594094863983221884709439786477976569523401227726524803219670699401833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanH0) + ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) / (13 : Rat))) = N3.frac (13198985715259452561208640234030122537015127890829561216756072162731508577596570833631085100594094863983221884709439786477976569523401227726524803219670699401833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47046016689 : Int) * 1099511627776 - (94092033377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082P03AtanUp - q11EdgeS002G006082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13198985715259452561208640234030122537015127890829561216756072162731508577596570833631085100594094863983221884709439786477976569523401227726524803219670699401833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanH0) + ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P03AtanUp - q11EdgeS002G006082P03AtanDown)) = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P03AtanSeries.lo = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4259e3b0e629cb8
  have hBridge52 : q11EdgeS002G006082P03AtanSeries.hi = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a77c8b1185eba19e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanH0) - ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) / (13 : Rat))) = q11EdgeS002G006082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanH0) + ((q11EdgeS002G006082P03AtanDown * q11EdgeS002G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P03AtanUp - q11EdgeS002G006082P03AtanDown)) = q11EdgeS002G006082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce508ef55e4e6f87 : q11EdgeS002G006082P03AtanShifted.lo = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35b9564ede05a8a1 : q11EdgeS002G006082P03AtanShifted.hi = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanShifted_exact : atanS q11EdgeS002G006082P03AtanReduced = q11EdgeS002G006082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P03AtanReduced q11EdgeS002G006082P03AtanRatio q11EdgeS002G006082P03AtanIndex q11EdgeS002G006082P03AtanSeries q11EdgeS002G006082P03AtanShifted
    q11EdgeS002G006082P03AtanIndex_exact q11EdgeS002G006082P03AtanRatio_exact q11EdgeS002G006082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03AtanSeries.lo = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4259e3b0e629cb8
  have hBridge5 : q11EdgeS002G006082P03AtanSeries.hi = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a77c8b1185eba19e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P03AtanSeries.lo) = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P03AtanSeries.hi) = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P03AtanShifted.lo = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce508ef55e4e6f87
  have hBridge17 : q11EdgeS002G006082P03AtanShifted.hi = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b9564ede05a8a1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P03AtanSeries.lo) = q11EdgeS002G006082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P03AtanSeries.hi) = q11EdgeS002G006082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_677006e53217ba03 : q11EdgeS002G006082P03AtanPositive.lo = N3.frac (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4a7822fab09ad19 : q11EdgeS002G006082P03AtanPositive.hi = N3.frac (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P03AtanPositive_exact : atanP q11EdgeS002G006082P03AtanMagnitude = q11EdgeS002G006082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P03AtanMagnitude q11EdgeS002G006082P03AtanReduced q11EdgeS002G006082P03AtanShifted q11EdgeS002G006082P03AtanPositive
    q11EdgeS002G006082P03AtanReduced_exact q11EdgeS002G006082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03AtanMagnitude = N3.frac (185206023993424619237) (15849228831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15849228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15849228831249999999 rfl
  have hInt7 : (1 : Int) * 15849228831250000000 < (185206023993424619237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169356795162174619236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P03AtanShifted.lo = N3.frac (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce508ef55e4e6f87
  have hBridge24 : q11EdgeS002G006082P03AtanShifted.hi = N3.frac (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b9564ede05a8a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13198985715400071724657624104092706584231161067072006820092415788221959302842895703606221442952414052395716880550334190590340330851726681790998344031292540379753 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P03AtanShifted.hi) = N3.frac (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13198985715259138567941240314958234858812901033101857395218902715556344776600442293540927438326904889420622543132737443215036896339213876660147010946331472240023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P03AtanShifted.lo) = N3.frac (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P03AtanPositive.lo = N3.frac (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_677006e53217ba03
  have hBridge46 : q11EdgeS002G006082P03AtanPositive.hi = N3.frac (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4a7822fab09ad19
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P03AtanShifted.hi) = q11EdgeS002G006082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P03AtanShifted.lo) = q11EdgeS002G006082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P03AtanValue_exact : atanI q11EdgeS002G006082P03AtanArgument = q11EdgeS002G006082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P03AtanArgument q11EdgeS002G006082P03AtanMagnitude q11EdgeS002G006082P03AtanPositive q11EdgeS002G006082P03AtanValue
    q11EdgeS002G006082P03AtanMagnitude_exact q11EdgeS002G006082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03AtanArgument = N3.frac (185206023993424619237) (15849228831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15849228831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15849228831249999999 rfl
  have hInt7 : (0 : Int) * 15849228831250000000 ≤ (185206023993424619237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185206023993424619237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P03AtanPositive.lo = N3.frac (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_677006e53217ba03
  have hBridge10 : q11EdgeS002G006082P03AtanPositive.hi = N3.frac (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4a7822fab09ad19
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1633245476464 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 358909671059933801220066873219036044839380409691273889536786465480574267571488240266997696339695559319255959408864230786050487673813308998130967979867387840112748749737951232 rfl
  have hInt13 : (4380523922104298945689692142777122000494026343458992603369617016248868994671266202874202622589133391234001531876085545971921248768755221079730875092147615362591465605364749307 : Int) * 1099511627776 < ((1633245476464 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2590087927593700409474815724652948031392592409588923179308710728037232669609483066227340329836711495857977854321654637186153338748374841603612702525401450559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P03AtanPositive.lo) = N3.frac (1633245476464) 1099511627776 := root129_rdn_cert (1633245476464 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1633245476466 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 365494603359362302050403239486657202510279883757294229872464400388786650107049363364391281160433919625881778019923839320655101975369814771889295547620124345878453218101428223 rfl
  have hInt17 : (4380523922106987032342246574990636900929410318253508266870465163744196038331580522987629326735821427297095596301584218427664737373855584682494179477496491527811220640019999749 : Int) * 1099511627776 ≤ (1633245476466 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2583502995294271908644479358385326873721692935522902838973032793129020287073921943129946745015973135551352035710595028651548724446818335829854374957648714054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082P03AtanPositive.hi) = N3.frac (1633245476466) 1099511627776 := root129_rup_cert (1633245476466 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P03AtanValue.lo = N3.frac (102077842279) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G006082P03AtanValue.hi = N3.frac (816622738233) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633245476464 : Int) * 68719476736 = (102077842279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P03AtanPositive.lo) = q11EdgeS002G006082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633245476466 : Int) * 549755813888 = (816622738233 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P03AtanPositive.hi) = q11EdgeS002G006082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P03 : EV := ⟨⟨((-290159173179 : Rat) / 549755813888), ((-36269896647 : Rat) / 68719476736)⟩, ⟨((1263822911865 : Rat) / 2199023255552), ((1263822911871 : Rat) / 2199023255552)⟩, ⟨((102077842279 : Rat) / 68719476736), ((816622738233 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G006082P03AtU_exact : edge q11EdgeS002G006082P03U q11EdgeS002G006082Y = q11EdgeS002G006082P03 := by
  refine q11Edge082_exact q11EdgeS002G006082P03U q11EdgeS002G006082Y q11EdgeS002G006082P03LogArgument q11EdgeS002G006082P03AtanArgument q11EdgeS002G006082P03LogValue q11EdgeS002G006082P03AtanValue q11EdgeS002G006082P03
    q11EdgeS002G006082P03LogArgument_exact q11EdgeS002G006082P03AtanArgument_exact q11EdgeS002G006082P03LogValue_exact q11EdgeS002G006082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P03U = N3.frac (555618071980273857711) (313879551109037851250) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (313879551109037851250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313879551109037851249 rfl
  have hInt18 : (0 : Int) * 313879551109037851250 ≤ (555618071980273857711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555618071980273857711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P03LogValue.lo = N3.frac (1263822911865) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082P03LogValue.hi = N3.frac (1263822911871) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1263822911865 : Int) * (2199023255552 : Int) = (1263822911865 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) = N3.frac (1263822911865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1263822911871 : Int) * (2199023255552 : Int) = (1263822911871 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) = N3.frac (1263822911871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P03AtanValue.lo = N3.frac (102077842279) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G006082P03AtanValue.hi = N3.frac (816622738233) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1263822911865 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-935200343687 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) - (1 : Rat)) = N3.frac (-935200343687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555618071980273857711 : Int) * (-935200343687 : Int) * (690228432330996787786169712640000 : Int) = (-519614211874660416415708535120457 : Int) * 313879551109037851250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) - (1 : Rat))) = N3.frac (-519614211874660416415708535120457) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269620481379295620228972544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (102077842279 : Int) * (269620481379295620228972544 : Int) = (60669565533004387740703125 : Int) * 251103640887230281 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.lo) = N3.frac (60669565533004387740703125) (269620481379295620228972544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269620481379295620228972544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-519614211874660416415708535120457 : Int) * 269620481379295620228972544 + (60669565533004387740703125 : Int) * 690228432330996787786169712640000) * (690228432330996787786169712640000 : Int) = (-364300124110169183799508535120457 : Int) * 690228432330996787786169712640000 * 269620481379295620228972544 := rfl
  have hBridge57 : ((q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.lo)) = N3.frac (-364300124110169183799508535120457) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1263822911871 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-935200343681 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) - (1 : Rat)) = N3.frac (-935200343681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313879551109037851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555618071980273857711 : Int) * (-935200343681 : Int) * (690228432330996787786169712640000 : Int) = (-519614211871326707983826891974191 : Int) * 313879551109037851250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) - (1 : Rat))) = N3.frac (-519614211871326707983826891974191) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (816622738233 : Int) * (2156963851034364961831780352 : Int) = (485356524264629448006796875 : Int) * 251103640887230281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.hi) = N3.frac (485356524264629448006796875) (2156963851034364961831780352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2156963851034364961831780352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690228432330996787786169712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-519614211871326707983826891974191 : Int) * 2156963851034364961831780352 + (485356524264629448006796875 : Int) * 690228432330996787786169712640000) * (690228432330996787786169712640000 : Int) = (-364300124106645284621651891974191 : Int) * 690228432330996787786169712640000 * 2156963851034364961831780352 := rfl
  have hBridge77 : ((q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.hi)) = N3.frac (-364300124106645284621651891974191) (690228432330996787786169712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-580318346358 : Int) * 690228432330996787786169712640000 ≤ (-364300124110169183799508535120457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227816359728901462889910258106368 rfl
  have hInt80 : (-364300124110169183799508535120457 : Int) * 1099511627776 < ((-580318346358 : Int)+1) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462412072602095324896259454533631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.lo))) = N3.frac (-580318346358) 1099511627776 := root129_rdn_cert (-580318346358 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690228432330996787786169712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-580318346352 : Int)-1) * 690228432330996787786169712640000 < (-364300124106645284621651891974191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651242319237583364485145411190783 rfl
  have hInt84 : (-364300124106645284621651891974191 : Int) * 1099511627776 ≤ (-580318346352 : Int) * 690228432330996787786169712640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38986113093413423301024301449216 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.hi))) = N3.frac (-580318346352) 1099511627776 := root129_rup_cert (-580318346352 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P03.g.lo = N3.frac (-290159173179) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-580318346358 : Int) * 549755813888 = (-290159173179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.lo))) = q11EdgeS002G006082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P03.g.hi = N3.frac (-36269896647) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-580318346352 : Int) * 68719476736 = (-36269896647 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P03AtanValue.hi))) = q11EdgeS002G006082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P03.l.lo = N3.frac (1263822911865) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1263822911865 : Int) * 2199023255552 = (1263822911865 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.lo) = q11EdgeS002G006082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P03.l.hi = N3.frac (1263822911871) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1263822911871 : Int) * 2199023255552 = (1263822911871 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P03LogValue.hi) = q11EdgeS002G006082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P03.a.lo = N3.frac (102077842279) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (102077842279 : Int) * 68719476736 = (102077842279 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G006082P03AtanValue.lo = q11EdgeS002G006082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P03.a.hi = N3.frac (816622738233) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (816622738233 : Int) * 549755813888 = (816622738233 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G006082P03AtanValue.hi = q11EdgeS002G006082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P03_exact : edge (q11EdgeS002G006082X - pinnedEdge 3) q11EdgeS002G006082Y = q11EdgeS002G006082P03 := by
  rw [q11EdgeS002G006082P03U_exact]
  exact q11EdgeS002G006082P03AtU_exact

end Li2Lean.P0.Q11Data
end
