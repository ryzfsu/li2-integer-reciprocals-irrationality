/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082P01U : Rat := ((79278903091418458543 : Rat) / 39200846170185722500)
def q11EdgeS001G037082P01LogArgument : Rat := ((6313484364092228104175261845378209682849 : Rat) / 1536706340458564627205650142847006250000)
def q11EdgeS001G037082P01AtanArgument : Rat := ((79278903091418458543 : Rat) / 5323522209375000000)
theorem q11EdgeS001G037082P01U_exact : q11EdgeS001G037082X - pinnedEdge 1 = q11EdgeS001G037082P01U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (12 : Int) * 78401692340371445000) * (39200846170185722500 : Int) = (79278903091418458543 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 1) = N3.frac (79278903091418458543) (39200846170185722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P01U = N3.frac (79278903091418458543) (39200846170185722500) := rfl
  have hInt9 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79278903091418458543 : Int) * 39200846170185722500 = (79278903091418458543 : Int) * 39200846170185722500 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 1) = q11EdgeS001G037082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P01LogArgument_exact : q11EdgeS001G037082P01U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P01LogArgument := by
  have hBridge1 : q11EdgeS001G037082P01U = N3.frac (79278903091418458543) (39200846170185722500) := rfl
  have hInt2 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79278903091418458543 : Int) * (79278903091418458543 : Int) * (1536706340458564627205650142847006250000 : Int) = (6285144475378519222837371220378209682849 : Int) * 39200846170185722500 * 39200846170185722500 := rfl
  have hBridge6 : (q11EdgeS001G037082P01U * q11EdgeS001G037082P01U) = N3.frac (6285144475378519222837371220378209682849) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01U ^ 2) = (q11EdgeS001G037082P01U * q11EdgeS001G037082P01U) := pow_two q11EdgeS001G037082P01U
  have hBridge8 : (q11EdgeS001G037082P01U ^ 2) = N3.frac (6285144475378519222837371220378209682849) (1536706340458564627205650142847006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6285144475378519222837371220378209682849 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 1536706340458564627205650142847006250000) * (1536706340458564627205650142847006250000 : Int) = (6313484364092228104175261845378209682849 : Int) * 1536706340458564627205650142847006250000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P01U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (6313484364092228104175261845378209682849) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P01LogArgument = N3.frac (6313484364092228104175261845378209682849) (1536706340458564627205650142847006250000) := rfl
  have hInt23 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6313484364092228104175261845378209682849 : Int) * 1536706340458564627205650142847006250000 = (6313484364092228104175261845378209682849 : Int) * 1536706340458564627205650142847006250000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P01U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P01AtanArgument_exact : q11EdgeS001G037082P01U / q11EdgeS001G037082Y = q11EdgeS001G037082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P01U = N3.frac (79278903091418458543) (39200846170185722500) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79278903091418458543 : Int) * 15680338468074289 * (5323522209375000000 : Int) = (79278903091418458543 : Int) * 39200846170185722500 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P01U / q11EdgeS001G037082Y) = N3.frac (79278903091418458543) (5323522209375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P01AtanArgument = N3.frac (79278903091418458543) (5323522209375000000) := rfl
  have hInt10 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79278903091418458543 : Int) * 5323522209375000000 = (79278903091418458543 : Int) * 5323522209375000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P01U / q11EdgeS001G037082Y) = q11EdgeS001G037082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P01LogK : Int := 2
def q11EdgeS001G037082P01LogDown : Rat := ((1129322709117 : Rat) / 1099511627776)
def q11EdgeS001G037082P01LogUp : Rat := ((564661354559 : Rat) / 549755813888)
def q11EdgeS001G037082P01LogY : Rat := ((29811081341 : Rat) / 2228834336893)
theorem q11EdgeS001G037082P01LogK_exact : logRed q11EdgeS001G037082P01LogArgument = q11EdgeS001G037082P01LogK := by
  have hBridge1 : q11EdgeS001G037082P01LogArgument = N3.frac (6313484364092228104175261845378209682849) (1536706340458564627205650142847006250000) := rfl
  have hInt2 : (1536706340458564627205650142847006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-203605592045660567423725792754324180351 : Int) * 6313484364092228104175261845378209682849 + (836503818575010149638584345241903114494 : Int) * 1536706340458564627205650142847006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P01LogArgument.num = (6313484364092228104175261845378209682849 : Int) ∧ q11EdgeS001G037082P01LogArgument.den = (1536706340458564627205650142847006250000 : Nat) := N3.canonical hInt2 (-203605592045660567423725792754324180351) (836503818575010149638584345241903114494) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6313484364092228104175261845378209682849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6313484364092228104175261845378209682849 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6313484364092228104175261845378209682849 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1536706340458564627205650142847006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1536706340458564627205650142847006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1536706340458564627205650142847006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6313484364092228104175261845378209682849 : Int) * 1 * (6146825361834258508822600571388025000000 : Int) = (6313484364092228104175261845378209682849 : Int) * 1536706340458564627205650142847006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P01LogArgument / pow2z (2 : Int)) = N3.frac (6313484364092228104175261845378209682849) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6313484364092228104175261845378209682849 : Int) * 3 ≤ (4 : Int) * 6146825361834258508822600571388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5646848355060349722764616749417470951453 rfl
  have hBridge42 : (q11EdgeS001G037082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt45 : (2 : Int) * 6146825361834258508822600571388025000000 ≤ (6313484364092228104175261845378209682849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6646802368608167294880584393358579048547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6313484364092228104175261845378209682849 : Int) - (Nat.log2 1536706340458564627205650142847006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G037082P01LogDown_exact : rdn (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK) = q11EdgeS001G037082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogArgument = N3.frac (6313484364092228104175261845378209682849) (1536706340458564627205650142847006250000) := rfl
  have hInt10 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6313484364092228104175261845378209682849 : Int) * 1 * (6146825361834258508822600571388025000000 : Int) = (6313484364092228104175261845378209682849 : Int) * 1536706340458564627205650142847006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK) = N3.frac (6313484364092228104175261845378209682849) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6146825361834258508822600571388025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129322709117 : Int) * 6146825361834258508822600571388025000000 ≤ (6313484364092228104175261845378209682849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5621371887988730365704400737824774213824 rfl
  have hInt18 : (6313484364092228104175261845378209682849 : Int) * 1099511627776 < ((1129322709117 : Int)+1) * 6146825361834258508822600571388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525453473845528143118199833563250786175 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK)) = N3.frac (1129322709117) 1099511627776 := root129_rdn_cert (1129322709117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P01LogDown = N3.frac (1129322709117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129322709117 : Int) * 1099511627776 = (1129322709117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK)) = q11EdgeS001G037082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P01LogUp_exact : rup (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK) = q11EdgeS001G037082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogArgument = N3.frac (6313484364092228104175261845378209682849) (1536706340458564627205650142847006250000) := rfl
  have hInt10 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6313484364092228104175261845378209682849 : Int) * 1 * (6146825361834258508822600571388025000000 : Int) = (6313484364092228104175261845378209682849 : Int) * 1536706340458564627205650142847006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK) = N3.frac (6313484364092228104175261845378209682849) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6146825361834258508822600571388025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129322709118 : Int)-1) * 6146825361834258508822600571388025000000 < (6313484364092228104175261845378209682849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5621371887988730365704400737824774213823 rfl
  have hInt18 : (6313484364092228104175261845378209682849 : Int) * 1099511627776 ≤ (1129322709118 : Int) * 6146825361834258508822600571388025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525453473845528143118199833563250786176 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK)) = N3.frac (1129322709118) 1099511627776 := root129_rup_cert (1129322709118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P01LogUp = N3.frac (564661354559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129322709118 : Int) * 549755813888 = (564661354559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P01LogArgument / pow2z q11EdgeS001G037082P01LogK)) = q11EdgeS001G037082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P01LogY_exact : logCoordinate q11EdgeS001G037082P01LogDown = q11EdgeS001G037082P01LogY := by
  have hBridge1 : q11EdgeS001G037082P01LogDown = N3.frac (1129322709117) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129322709117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29811081341 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P01LogDown - (1 : Rat)) = N3.frac (29811081341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129322709117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228834336893 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P01LogDown + (1 : Rat)) = N3.frac (2228834336893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29811081341 : Int) * 1099511627776 * (2228834336893 : Int) = (29811081341 : Int) * 1099511627776 * (2228834336893 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P01LogDown - (1 : Rat)) / (q11EdgeS001G037082P01LogDown + (1 : Rat))) = N3.frac (29811081341) (2228834336893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P01LogDown = ((q11EdgeS001G037082P01LogDown - (1 : Rat)) / (q11EdgeS001G037082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P01LogDown = N3.frac (29811081341) (2228834336893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt23 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29811081341 : Int) * 2228834336893 = (29811081341 : Int) * 2228834336893 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P01LogDown = q11EdgeS001G037082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P01LogH0 : Rat := ((10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692 : Rat) / 10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785)
def q11EdgeS001G037082P01LogH1 : Rat := ((703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747 : Rat) / 2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465)
def q11EdgeS001G037082P01LogH2 : Rat := ((84968015038521510350823289440802552876102157362642410137353894242490745921632 : Rat) / 424785787391115979914668380716526995393505545143958001295279518149057601546785)
def q11EdgeS001G037082P01LogH3 : Rat := ((2443468735374237771883236060160530156254261721457055 : Rat) / 17101901222096929099233737154037493079762920303111493)
def q11EdgeS001G037082P01LogH4 : Rat := ((54652725819582326695052468 : Rat) / 491802547630012643068451451)
def q11EdgeS001G037082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P01LogP1 : Rat := ((888700570719718358281 : Rat) / 4967702501313259020893449)
def q11EdgeS001G037082P01LogP2 : Rat := ((789788704397553131005572355586697881274961 : Rat) / 24678068141554010244204526917803020317118211115601)
def q11EdgeS001G037082P01LogP3 : Rat := ((701885672346092403847821770186942945932466325100925982072302041 : Rat) / 122593300834376906180279474954264645135210835539381818555636224574042597849)
def q11EdgeS001G037082P01LogP4 : Rat := ((623766197593965560374114906966424334404499852131726637994420274498838233190885551521 : Rat) / 609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201)
def q11EdgeS001G037082P01LogP5 : Rat := ((554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401 : Rat) / 3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249)
def q11EdgeS001G037082P01LogP6 : Rat := ((492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681 : Rat) / 15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801)
theorem q11EdgeS001G037082P01LogH6_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 6 0 = q11EdgeS001G037082P01LogH6 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P01LogH5_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 5 1 = q11EdgeS001G037082P01LogH5 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888700570719718358281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4967702501313259020893449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH6)) = q11EdgeS001G037082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 5 0 q11EdgeS001G037082P01LogH6 q11EdgeS001G037082P01LogH5 q11EdgeS001G037082P01LogH6_exact hBridge32
theorem q11EdgeS001G037082P01LogH4_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 4 2 = q11EdgeS001G037082P01LogH4 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH4 = N3.frac (54652725819582326695052468) (491802547630012643068451451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54644727514445849229827939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888700570719718358281 : Int) * (1 : Int) * (54644727514445849229827939 : Int) = (888700570719718358281 : Int) * 4967702501313259020893449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH5) = N3.frac (888700570719718358281) (54644727514445849229827939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54644727514445849229827939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491802547630012643068451451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54644727514445849229827939 + (888700570719718358281 : Int) * 9) * (491802547630012643068451451 : Int) = (54652725819582326695052468 : Int) * 9 * 54644727514445849229827939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH5)) = N3.frac (54652725819582326695052468) (491802547630012643068451451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491802547630012643068451451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491802547630012643068451451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54652725819582326695052468 : Int) * 491802547630012643068451451 = (54652725819582326695052468 : Int) * 491802547630012643068451451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH5)) = q11EdgeS001G037082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 4 1 q11EdgeS001G037082P01LogH5 q11EdgeS001G037082P01LogH4 q11EdgeS001G037082P01LogH5_exact hBridge32
theorem q11EdgeS001G037082P01LogH3_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 3 3 = q11EdgeS001G037082P01LogH3 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH3 = N3.frac (2443468735374237771883236060160530156254261721457055) (17101901222096929099233737154037493079762920303111493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P01LogH4 = N3.frac (54652725819582326695052468) (491802547630012643068451451) := rfl
  have hInt19 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491802547630012643068451451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2443128746013847014176248164862499011394702900444499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888700570719718358281 : Int) * (54652725819582326695052468 : Int) * (2443128746013847014176248164862499011394702900444499 : Int) = (48569908627251100998270756861592122794117287508 : Int) * 4967702501313259020893449 * 491802547630012643068451451 := rfl
  have hBridge23 : ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH4) = N3.frac (48569908627251100998270756861592122794117287508) (2443128746013847014176248164862499011394702900444499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2443128746013847014176248164862499011394702900444499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17101901222096929099233737154037493079762920303111493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2443128746013847014176248164862499011394702900444499 + (48569908627251100998270756861592122794117287508 : Int) * 7) * (17101901222096929099233737154037493079762920303111493 : Int) = (2443468735374237771883236060160530156254261721457055 : Int) * 7 * 2443128746013847014176248164862499011394702900444499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH4)) = N3.frac (2443468735374237771883236060160530156254261721457055) (17101901222096929099233737154037493079762920303111493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17101901222096929099233737154037493079762920303111493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17101901222096929099233737154037493079762920303111493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2443468735374237771883236060160530156254261721457055 : Int) * 17101901222096929099233737154037493079762920303111493 = (2443468735374237771883236060160530156254261721457055 : Int) * 17101901222096929099233737154037493079762920303111493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH4)) = q11EdgeS001G037082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 3 2 q11EdgeS001G037082P01LogH4 q11EdgeS001G037082P01LogH3 q11EdgeS001G037082P01LogH4_exact hBridge32
theorem q11EdgeS001G037082P01LogH2_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 2 4 = q11EdgeS001G037082P01LogH2 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH2 = N3.frac (84968015038521510350823289440802552876102157362642410137353894242490745921632) (424785787391115979914668380716526995393505545143958001295279518149057601546785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P01LogH3 = N3.frac (2443468735374237771883236060160530156254261721457055) (17101901222096929099233737154037493079762920303111493) := rfl
  have hInt19 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17101901222096929099233737154037493079762920303111493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84957157478223195982933676143305399078701109028791600259055903629811520309357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888700570719718358281 : Int) * (2443468735374237771883236060160530156254261721457055 : Int) * (84957157478223195982933676143305399078701109028791600259055903629811520309357 : Int) = (2171512059662873577922659499430759480209666770161975659598122535845122455 : Int) * 4967702501313259020893449 * 17101901222096929099233737154037493079762920303111493 := rfl
  have hBridge23 : ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH3) = N3.frac (2171512059662873577922659499430759480209666770161975659598122535845122455) (84957157478223195982933676143305399078701109028791600259055903629811520309357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84957157478223195982933676143305399078701109028791600259055903629811520309357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424785787391115979914668380716526995393505545143958001295279518149057601546785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84957157478223195982933676143305399078701109028791600259055903629811520309357 + (2171512059662873577922659499430759480209666770161975659598122535845122455 : Int) * 5) * (424785787391115979914668380716526995393505545143958001295279518149057601546785 : Int) = (84968015038521510350823289440802552876102157362642410137353894242490745921632 : Int) * 5 * 84957157478223195982933676143305399078701109028791600259055903629811520309357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH3)) = N3.frac (84968015038521510350823289440802552876102157362642410137353894242490745921632) (424785787391115979914668380716526995393505545143958001295279518149057601546785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424785787391115979914668380716526995393505545143958001295279518149057601546785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424785787391115979914668380716526995393505545143958001295279518149057601546785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84968015038521510350823289440802552876102157362642410137353894242490745921632 : Int) * 424785787391115979914668380716526995393505545143958001295279518149057601546785 = (84968015038521510350823289440802552876102157362642410137353894242490745921632 : Int) * 424785787391115979914668380716526995393505545143958001295279518149057601546785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH3)) = q11EdgeS001G037082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 2 3 q11EdgeS001G037082P01LogH3 q11EdgeS001G037082P01LogH2 q11EdgeS001G037082P01LogH3_exact hBridge32
theorem q11EdgeS001G037082P01LogH1_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 1 5 = q11EdgeS001G037082P01LogH1 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH1 = N3.frac (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747) (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P01LogH2 = N3.frac (84968015038521510350823289440802552876102157362642410137353894242490745921632) (424785787391115979914668380716526995393505545143958001295279518149057601546785) := rfl
  have hInt19 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424785787391115979914668380716526995393505545143958001295279518149057601546785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888700570719718358281 : Int) * (84968015038521510350823289440802552876102157362642410137353894242490745921632 : Int) * (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) = (75511123457655678495957577698515296231521622517471946090723496289142660597987071497292079324234592 : Int) * 4967702501313259020893449 * 424785787391115979914668380716526995393505545143958001295279518149057601546785 := rfl
  have hBridge23 : ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH2) = N3.frac (75511123457655678495957577698515296231521622517471946090723496289142660597987071497292079324234592) (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 + (75511123457655678495957577698515296231521622517471946090723496289142660597987071497292079324234592 : Int) * 3) * (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) = (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747 : Int) * 3 * 2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH2)) = N3.frac (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747) (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747 : Int) * 2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 = (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747 : Int) * 2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH2)) = q11EdgeS001G037082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 1 4 q11EdgeS001G037082P01LogH2 q11EdgeS001G037082P01LogH1 q11EdgeS001G037082P01LogH2_exact hBridge32
theorem q11EdgeS001G037082P01LogH0_exact : hsum (q11EdgeS001G037082P01LogY ^ 2) 0 6 = q11EdgeS001G037082P01LogH0 := by
  have hBridge1 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt2 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge6 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge8 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P01LogH0 = N3.frac (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692) (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P01LogH1 = N3.frac (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747) (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465) := rfl
  have hInt19 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (888700570719718358281 : Int) * (703478650638514021828748513245806918215351411699958457618495883500752630253177154206210198177682071747 : Int) * (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) = (625181878311584774675485710288186635610017920113122502702067970682857232228716099327746175469868196007580794401717693586907 : Int) * 4967702501313259020893449 * 2110209418545169098450757667004325208757359670232322957017215480013390462777737501404138718295073511465 := rfl
  have hBridge23 : ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH1) = N3.frac (625181878311584774675485710288186635610017920113122502702067970682857232228716099327746175469868196007580794401717693586907) (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 + (625181878311584774675485710288186635610017920113122502702067970682857232228716099327746175469868196007580794401717693586907 : Int) * 1) * (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) = (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692 : Int) * 1 * 10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH1)) = N3.frac (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692) (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692 : Int) * 10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 = (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692 : Int) * 10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P01LogY ^ 2) * q11EdgeS001G037082P01LogH1)) = q11EdgeS001G037082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 0 5 q11EdgeS001G037082P01LogH1 q11EdgeS001G037082P01LogH0 q11EdgeS001G037082P01LogH1_exact hBridge32
theorem q11EdgeS001G037082P01LogP0_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P01LogP0 := by
  have hBridge1 : q11EdgeS001G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P01LogP1_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P01LogP1 := by
  have hBridge1 : q11EdgeS001G037082P01LogP1 = N3.frac (888700570719718358281) (4967702501313259020893449) := rfl
  have hBridge2 : q11EdgeS001G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt4 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge8 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge10 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (888700570719718358281 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 1 * 4967702501313259020893449 := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogP0 * (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (888700570719718358281 : Int) * 4967702501313259020893449 = (888700570719718358281 : Int) * 4967702501313259020893449 := rfl
  have hBridge19 : (q11EdgeS001G037082P01LogP0 * (q11EdgeS001G037082P01LogY ^ 2)) = q11EdgeS001G037082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 0 q11EdgeS001G037082P01LogP0 q11EdgeS001G037082P01LogP1 q11EdgeS001G037082P01LogP0_exact hBridge19
theorem q11EdgeS001G037082P01LogP2_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P01LogP2 := by
  have hBridge1 : q11EdgeS001G037082P01LogP2 = N3.frac (789788704397553131005572355586697881274961) (24678068141554010244204526917803020317118211115601) := rfl
  have hBridge2 : q11EdgeS001G037082P01LogP1 = N3.frac (888700570719718358281) (4967702501313259020893449) := rfl
  have hBridge3 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt4 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge8 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge10 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge9.trans hBridge8
  have hInt11 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24678068141554010244204526917803020317118211115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (888700570719718358281 : Int) * (888700570719718358281 : Int) * (24678068141554010244204526917803020317118211115601 : Int) = (789788704397553131005572355586697881274961 : Int) * 4967702501313259020893449 * 4967702501313259020893449 := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogP1 * (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (789788704397553131005572355586697881274961) (24678068141554010244204526917803020317118211115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24678068141554010244204526917803020317118211115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24678068141554010244204526917803020317118211115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (789788704397553131005572355586697881274961 : Int) * 24678068141554010244204526917803020317118211115601 = (789788704397553131005572355586697881274961 : Int) * 24678068141554010244204526917803020317118211115601 := rfl
  have hBridge19 : (q11EdgeS001G037082P01LogP1 * (q11EdgeS001G037082P01LogY ^ 2)) = q11EdgeS001G037082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 1 q11EdgeS001G037082P01LogP1 q11EdgeS001G037082P01LogP2 q11EdgeS001G037082P01LogP1_exact hBridge19
theorem q11EdgeS001G037082P01LogP3_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P01LogP3 := by
  have hBridge1 : q11EdgeS001G037082P01LogP3 = N3.frac (701885672346092403847821770186942945932466325100925982072302041) (122593300834376906180279474954264645135210835539381818555636224574042597849) := rfl
  have hBridge2 : q11EdgeS001G037082P01LogP2 = N3.frac (789788704397553131005572355586697881274961) (24678068141554010244204526917803020317118211115601) := rfl
  have hBridge3 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt4 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge8 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge10 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge9.trans hBridge8
  have hInt11 : (24678068141554010244204526917803020317118211115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122593300834376906180279474954264645135210835539381818555636224574042597849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (789788704397553131005572355586697881274961 : Int) * (888700570719718358281 : Int) * (122593300834376906180279474954264645135210835539381818555636224574042597849 : Int) = (701885672346092403847821770186942945932466325100925982072302041 : Int) * 24678068141554010244204526917803020317118211115601 * 4967702501313259020893449 := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogP2 * (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (701885672346092403847821770186942945932466325100925982072302041) (122593300834376906180279474954264645135210835539381818555636224574042597849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122593300834376906180279474954264645135210835539381818555636224574042597849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122593300834376906180279474954264645135210835539381818555636224574042597849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (701885672346092403847821770186942945932466325100925982072302041 : Int) * 122593300834376906180279474954264645135210835539381818555636224574042597849 = (701885672346092403847821770186942945932466325100925982072302041 : Int) * 122593300834376906180279474954264645135210835539381818555636224574042597849 := rfl
  have hBridge19 : (q11EdgeS001G037082P01LogP2 * (q11EdgeS001G037082P01LogY ^ 2)) = q11EdgeS001G037082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 2 q11EdgeS001G037082P01LogP2 q11EdgeS001G037082P01LogP3 q11EdgeS001G037082P01LogP2_exact hBridge19
theorem q11EdgeS001G037082P01LogP4_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P01LogP4 := by
  have hBridge1 : q11EdgeS001G037082P01LogP4 = N3.frac (623766197593965560374114906966424334404499852131726637994420274498838233190885551521) (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201) := rfl
  have hBridge2 : q11EdgeS001G037082P01LogP3 = N3.frac (701885672346092403847821770186942945932466325100925982072302041) (122593300834376906180279474954264645135210835539381818555636224574042597849) := rfl
  have hBridge3 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt4 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge8 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge10 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge9.trans hBridge8
  have hInt11 : (122593300834376906180279474954264645135210835539381818555636224574042597849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (701885672346092403847821770186942945932466325100925982072302041 : Int) * (888700570719718358281 : Int) * (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 : Int) = (623766197593965560374114906966424334404499852131726637994420274498838233190885551521 : Int) * 122593300834376906180279474954264645135210835539381818555636224574042597849 * 4967702501313259020893449 := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogP3 * (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (623766197593965560374114906966424334404499852131726637994420274498838233190885551521) (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (623766197593965560374114906966424334404499852131726637994420274498838233190885551521 : Int) * 609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 = (623766197593965560374114906966424334404499852131726637994420274498838233190885551521 : Int) * 609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 := rfl
  have hBridge19 : (q11EdgeS001G037082P01LogP3 * (q11EdgeS001G037082P01LogY ^ 2)) = q11EdgeS001G037082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 3 q11EdgeS001G037082P01LogP3 q11EdgeS001G037082P01LogP4 q11EdgeS001G037082P01LogP3_exact hBridge19
theorem q11EdgeS001G037082P01LogP5_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P01LogP5 := by
  have hBridge1 : q11EdgeS001G037082P01LogP5 = N3.frac (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401) (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249) := rfl
  have hBridge2 : q11EdgeS001G037082P01LogP4 = N3.frac (623766197593965560374114906966424334404499852131726637994420274498838233190885551521) (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201) := rfl
  have hBridge3 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt4 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge8 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge10 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge9.trans hBridge8
  have hInt11 : (609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (623766197593965560374114906966424334404499852131726637994420274498838233190885551521 : Int) * (888700570719718358281 : Int) * (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 : Int) = (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401 : Int) * 609007047199183000995889658587106842354216355045403450798619186151050638608293651198885632985591201 * 4967702501313259020893449 := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogP4 * (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401) (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401 : Int) * 3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 = (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401 : Int) * 3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 := rfl
  have hBridge19 : (q11EdgeS001G037082P01LogP4 * (q11EdgeS001G037082P01LogY ^ 2)) = q11EdgeS001G037082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 4 q11EdgeS001G037082P01LogP4 q11EdgeS001G037082P01LogP5 q11EdgeS001G037082P01LogP4_exact hBridge19
theorem q11EdgeS001G037082P01LogP6_exact : (q11EdgeS001G037082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P01LogP6 := by
  have hBridge1 : q11EdgeS001G037082P01LogP6 = N3.frac (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681) (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801) := rfl
  have hBridge2 : q11EdgeS001G037082P01LogP5 = N3.frac (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401) (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249) := rfl
  have hBridge3 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hInt4 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge8 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge10 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge9.trans hBridge8
  have hInt11 : (3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (554341375797425805748356076411470445857473601100795957624978508817893760575178131675415860203257362495401 : Int) * (888700570719718358281 : Int) * (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 : Int) = (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681 : Int) * 3025365831688783390526793096688901058651161608500323020530358367089913152511518738671404082456215599022432844651226492942249 * 4967702501313259020893449 := rfl
  have hBridge15 : (q11EdgeS001G037082P01LogP5 * (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681) (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681 : Int) * 15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 = (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681 : Int) * 15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 := rfl
  have hBridge19 : (q11EdgeS001G037082P01LogP5 * (q11EdgeS001G037082P01LogY ^ 2)) = q11EdgeS001G037082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01LogY ^ 2) 5 q11EdgeS001G037082P01LogP5 q11EdgeS001G037082P01LogP6 q11EdgeS001G037082P01LogP5_exact hBridge19
def q11EdgeS001G037082P01LogPositive : QI := ⟨((388415219039 : Rat) / 274877906944), ((776830438079 : Rat) / 549755813888)⟩
theorem q11EdgeS001G037082P01LogPositive_exact : logPos q11EdgeS001G037082P01LogArgument q11EdgeS001G037082P01LogK = q11EdgeS001G037082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P01LogArgument q11EdgeS001G037082P01LogK q11EdgeS001G037082P01LogDown q11EdgeS001G037082P01LogUp q11EdgeS001G037082P01LogY q11EdgeS001G037082P01LogH0 q11EdgeS001G037082P01LogP6 q11EdgeS001G037082P01LogPositive
    q11EdgeS001G037082P01LogDown_exact q11EdgeS001G037082P01LogUp_exact q11EdgeS001G037082P01LogY_exact q11EdgeS001G037082P01LogH0_exact q11EdgeS001G037082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01LogDown = N3.frac (1129322709117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P01LogUp = N3.frac (564661354559) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082P01LogY = N3.frac (29811081341) (2228834336893) := rfl
  have hBridge7 : q11EdgeS001G037082P01LogH0 = N3.frac (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692) (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785) := rfl
  have hBridge8 : q11EdgeS001G037082P01LogP6 = N3.frac (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681) (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129322709117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129322709116 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228834336893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228834336892 rfl
  have hInt15 : (0 : Int) * 2228834336893 ≤ (29811081341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29811081341 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G037082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29811081341 : Int) * (10483517788679946032950013565737330354861884991373732388640393809937231930684641145595742891886256918808737387510901515738479692 : Int) * (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) = (312525001538158320203763120595249005848976048298429419568525004266311715190022311010750115253343773926631303080595322609920009781888626972 : Int) * 2228834336893 * 10482892606801634448175338080027042168226274973453619266137691741966549073452412429496415145710787050612729806716499798044892785 := rfl
  have hBridge21 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0) = N3.frac (312525001538158320203763120595249005848976048298429419568525004266311715190022311010750115253343773926631303080595322609920009781888626972) (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (312525001538158320203763120595249005848976048298429419568525004266311715190022311010750115253343773926631303080595322609920009781888626972 : Int) * (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) = (625050003076316640407526241190498011697952096596858839137050008532623430380044622021500230506687547853262606161190645219840019563777253944 : Int) * 1 * 23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) = N3.frac (625050003076316640407526241190498011697952096596858839137050008532623430380044622021500230506687547853262606161190645219840019563777253944) (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33497412935418735189793046139092988889386473299727605386138565513758755373719693746440657768304100855889639426875257479781631201613865136295098248476291747269293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29811081341 : Int) * (492643497044726183017427489808947787701165027187921992493576188048422987466926312828917617158238280779797282982286109132765681 : Int) * (33497412935418735189793046139092988889386473299727605386138565513758755373719693746440657768304100855889639426875257479781631201613865136295098248476291747269293 : Int) = (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * 2228834336893 * 15029117409468037441046533080796200928697226365055864897687792153666622704297480668165284192585456504700413395003345963368918261462668497228739426801 := rfl
  have hBridge31 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) = N3.frac (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221) (33497412935418735189793046139092988889386473299727605386138565513758755373719693746440657768304100855889639426875257479781631201613865136295098248476291747269293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228834336893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29811081341 : Int) * (29811081341 : Int) * (4967702501313259020893449 : Int) = (888700570719718358281 : Int) * 2228834336893 * 2228834336893 := rfl
  have hBridge36 : (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) = N3.frac (888700570719718358281) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G037082P01LogY ^ 2) = (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogY) := pow_two q11EdgeS001G037082P01LogY
  have hBridge38 : (q11EdgeS001G037082P01LogY ^ 2) = N3.frac (888700570719718358281) (4967702501313259020893449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4967702501313259020893449 - (888700570719718358281 : Int) * 1) * (4967702501313259020893449 : Int) = (4966813800742539302535168 : Int) * 1 * 4967702501313259020893449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2)) = N3.frac (4966813800742539302535168) (4967702501313259020893449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33497412935418735189793046139092988889386473299727605386138565513758755373719693746440657768304100855889639426875257479781631201613865136295098248476291747269293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4967702501313259020893449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33491420392591246839741870765284344870848037590374837741920088765313275703656317954064094744270614251442883751678775669638031219831159754906745879226998352510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4966813800742539302535168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * 4967702501313259020893449 * (33491420392591246839741870765284344870848037590374837741920088765313275703656317954064094744270614251442883751678775669638031219831159754906745879226998352510976 : Int) = (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * 33497412935418735189793046139092988889386473299727605386138565513758755373719693746440657768304100855889639426875257479781631201613865136295098248476291747269293 * (4966813800742539302535168 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))) = N3.frac (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221) (33491420392591246839741870765284344870848037590374837741920088765313275703656317954064094744270614251442883751678775669638031219831159754906745879226998352510976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33491420392591246839741870765284344870848037590374837741920088765313275703656317954064094744270614251442883751678775669638031219831159754906745879226998352510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * (16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 : Int) = (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * 1 * 33491420392591246839741870765284344870848037590374837741920088765313275703656317954064094744270614251442883751678775669638031219831159754906745879226998352510976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2)))) = N3.frac (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221) (16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G037082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G037082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G037082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G037082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((564661354559 : Int) * 1099511627776 - (1129322709117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G037082P01LogUp - q11EdgeS001G037082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129322709117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129322709117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129322709117 : Int) = (1 : Int) * 1099511627776 * (1129322709117 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G037082P01LogUp - q11EdgeS001G037082P01LogDown) / q11EdgeS001G037082P01LogDown) = N3.frac (1) (1129322709117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (716344269508201668516701124701915154182027470683017362813290787480311730328204578461926470919121471489195013577573812933924556646388694757727620194577464762040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((625050003076316640407526241190498011697952096596858839137050008532623430380044622021500230506687547853262606161190645219840019563777253944 : Int) * 16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 - (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * 23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005) * (716344269508201668516701124701915154182027470683017362813290787480311730328204578461926470919121471489195013577573812933924556646388694757727620194577464762040320 : Int) = (19163623342182815654811913295935601720630351275697892864078702369115895205144467568759569584243955621009131839389823445673342851157735235381088536060604219859451 : Int) * 23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 * 16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) = N3.frac (19163623342182815654811913295935601720630351275697892864078702369115895205144467568759569584243955621009131839389823445673342851157735235381088536060604219859451) (716344269508201668516701124701915154182027470683017362813290787480311730328204578461926470919121471489195013577573812933924556646388694757727620194577464762040320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G037082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (716344269508201668516701124701915154182027470683017362813290787480311730328204578461926470919121471489195013577573812933924556646388694757727620194577464762040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (68315913153476874210043060751143947046473261898328529626206473110228703530140359731857916919624468945426465375668889325516181625975484348080408114869829632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19163623342182815654811913295935601720630351275697892864078702369115895205144467568759569584243955621009131839389823445673342851157735235381088536060604219859451 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 716344269508201668516701124701915154182027470683017362813290787480311730328204578461926470919121471489195013577573812933924556646388694757727620194577464762040320) * (68315913153476874210043060751143947046473261898328529626206473110228703530140359731857916919624468945426465375668889325516181625975484348080408114869829632000000000000000000000 : Int) = (96533550718493460630401028792333318573795033745813701433011013144337995261410990417975240922165394890480196911979209337192933848040830806805970946460586784924903985224472285963 : Int) * 716344269508201668516701124701915154182027470683017362813290787480311730328204578461926470919121471489195013577573812933924556646388694757727620194577464762040320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogK : Rat) * L2.lo)) = N3.frac (96533550718493460630401028792333318573795033745813701433011013144337995261410990417975240922165394890480196911979209337192933848040830806805970946460586784924903985224472285963) (68315913153476874210043060751143947046473261898328529626206473110228703530140359731857916919624468945426465375668889325516181625975484348080408114869829632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6447098425573815016650310122317236387638247236147156265319617087322805572953841206157338238272093243402755122198164316405321009817498252819548581751197182858362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((625050003076316640407526241190498011697952096596858839137050008532623430380044622021500230506687547853262606161190645219840019563777253944 : Int) * 16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 + (14686235362515025357004983719263991048781430025963619010988791161892249726150763858996074902092138656586533712475726261491280684584258221 : Int) * 23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005) * (6447098425573815016650310122317236387638247236147156265319617087322805572953841206157338238272093243402755122198164316405321009817498252819548581751197182858362880 : Int) = (172472610079645340893318528064649552055198055318744869049815883023163048832938669488030783290484736677253613532183021957825657291378223427651145110672567857565229 : Int) * 23364630992001253096887465623393164298526758534436978675132891462939655463915851207487793565210944029109554868097545885017357028300755017005 * 16745710196295623419870935382642172435424018795187418870960044382656637851828158977032047372135307125721441875839387834819015609915579877453372939613499176255488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) = N3.frac (172472610079645340893318528064649552055198055318744869049815883023163048832938669488030783290484736677253613532183021957825657291378223427651145110672567857565229) (6447098425573815016650310122317236387638247236147156265319617087322805572953841206157338238272093243402755122198164316405321009817498252819548581751197182858362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6447098425573815016650310122317236387638247236147156265319617087322805572953841206157338238272093243402755122198164316405321009817498252819548581751197182858362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129322709117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2149032808524605005550103374105745462546082412049052088439872362440935190984613735385779412757364414467585040732721438801773669939166084273182860583732394286120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((172472610079645340893318528064649552055198055318744869049815883023163048832938669488030783290484736677253613532183021957825657291378223427651145110672567857565229 : Int) * 1129322709117 + (1 : Int) * 6447098425573815016650310122317236387638247236147156265319617087322805572953841206157338238272093243402755122198164316405321009817498252819548581751197182858362880) * (2149032808524605005550103374105745462546082412049052088439872362440935190984613735385779412757364414467585040732721438801773669939166084273182860583732394286120960 : Int) = (57490870028451386479580314942171369082597000710863442681412087124371591491389505722468833688845543264457555879191072104523864848858391865231886684893594182916623 : Int) * 6447098425573815016650310122317236387638247236147156265319617087322805572953841206157338238272093243402755122198164316405321009817498252819548581751197182858362880 * 1129322709117 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogUp - q11EdgeS001G037082P01LogDown) / q11EdgeS001G037082P01LogDown)) = N3.frac (57490870028451386479580314942171369082597000710863442681412087124371591491389505722468833688845543264457555879191072104523864848858391865231886684893594182916623) (2149032808524605005550103374105745462546082412049052088439872362440935190984613735385779412757364414467585040732721438801773669939166084273182860583732394286120960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G037082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2149032808524605005550103374105745462546082412049052088439872362440935190984613735385779412757364414467585040732721438801773669939166084273182860583732394286120960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (204947739460430622630129182253431841139419785694985588878619419330686110590421079195573750758873406836279396127006667976548544877926453044241224344609488896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((57490870028451386479580314942171369082597000710863442681412087124371591491389505722468833688845543264457555879191072104523864848858391865231886684893594182916623 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2149032808524605005550103374105745462546082412049052088439872362440935190984613735385779412757364414467585040732721438801773669939166084273182860583732394286120960) * (204947739460430622630129182253431841139419785694985588878619419330686110590421079195573750758873406836279396127006667976548544877926453044241224344609488896000000000000000000000 : Int) = (289600652155661860345739776199331744159400672224377793200387652245163225329371888007796877105150026059399281301670234002602724118819093242551183905722217669445716796635585054431 : Int) * 2149032808524605005550103374105745462546082412049052088439872362440935190984613735385779412757364414467585040732721438801773669939166084273182860583732394286120960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogUp - q11EdgeS001G037082P01LogDown) / q11EdgeS001G037082P01LogDown)) + ((q11EdgeS001G037082P01LogK : Rat) * L2.hi)) = N3.frac (289600652155661860345739776199331744159400672224377793200387652245163225329371888007796877105150026059399281301670234002602724118819093242551183905722217669445716796635585054431) (204947739460430622630129182253431841139419785694985588878619419330686110590421079195573750758873406836279396127006667976548544877926453044241224344609488896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (68315913153476874210043060751143947046473261898328529626206473110228703530140359731857916919624468945426465375668889325516181625975484348080408114869829632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553660876156 : Int) * 68315913153476874210043060751143947046473261898328529626206473110228703530140359731857916919624468945426465375668889325516181625975484348080408114869829632000000000000000000000 ≤ (96533550718493460630401028792333318573795033745813701433011013144337995261410990417975240922165394890480196911979209337192933848040830806805970946460586784924903985224472285963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59713961283904138013210326733635800860118357270450692269419315620731258348903329347031602482219008351344778173594121855761608487569146252331323777324544122668975889777885708288 rfl
  have hInt114 : (96533550718493460630401028792333318573795033745813701433011013144337995261410990417975240922165394890480196911979209337192933848040830806805970946460586784924903985224472285963 : Int) * 1099511627776 < ((1553660876156 : Int)+1) * 68315913153476874210043060751143947046473261898328529626206473110228703530140359731857916919624468945426465375668889325516181625975484348080408114869829632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8601951869572736196832734017508146186354904627877837356787157489497445181237030384826314437405460594081687202074767469754573138406338095749084337545285509331024110222114291711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogK : Rat) * L2.lo))) = N3.frac (1553660876156) 1099511627776 := root129_rdn_cert (1553660876156 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (204947739460430622630129182253431841139419785694985588878619419330686110590421079195573750758873406836279396127006667976548544877926453044241224344609488896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553660876158 : Int)-1) * 204947739460430622630129182253431841139419785694985588878619419330686110590421079195573750758873406836279396127006667976548544877926453044241224344609488896000000000000000000000 < (289600652155661860345739776199331744159400672224377793200387652245163225329371888007796877105150026059399281301670234002602724118819093242551183905722217669445716796635585054431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173731815345190429876338739379232496521772931900489912422073808847747852550519765110930957757562607991906877542938452651988799862633704672192252445526522067896483483526371475455 rfl
  have hInt118 : (289600652155661860345739776199331744159400672224377793200387652245163225329371888007796877105150026059399281301670234002602724118819093242551183905722217669445716796635585054431 : Int) * 1099511627776 ≤ (1553660876158 : Int) * 204947739460430622630129182253431841139419785694985588878619419330686110590421079195573750758873406836279396127006667976548544877926453044241224344609488896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31215924115240192753790442874199344617646853794495676456545610482938258039901314084642793001310798844372518584068215324559745015292748372048971899082966828103516516473628524544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogUp - q11EdgeS001G037082P01LogDown) / q11EdgeS001G037082P01LogDown)) + ((q11EdgeS001G037082P01LogK : Rat) * L2.hi))) = N3.frac (1553660876158) 1099511627776 := root129_rup_cert (1553660876158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G037082P01LogPositive.lo = N3.frac (388415219039) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G037082P01LogPositive.hi = N3.frac (776830438079) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553660876156 : Int) * 274877906944 = (388415219039 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogK : Rat) * L2.lo))) = q11EdgeS001G037082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553660876158 : Int) * 549755813888 = (776830438079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P01LogY * q11EdgeS001G037082P01LogP6) / ((1 : Rat) - (q11EdgeS001G037082P01LogY ^ 2))))) + ((q11EdgeS001G037082P01LogUp - q11EdgeS001G037082P01LogDown) / q11EdgeS001G037082P01LogDown)) + ((q11EdgeS001G037082P01LogK : Rat) * L2.hi))) = q11EdgeS001G037082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G037082P01LogValue : QI := ⟨((388415219039 : Rat) / 274877906944), ((776830438079 : Rat) / 549755813888)⟩
theorem q11EdgeS001G037082P01LogValue_exact : logI q11EdgeS001G037082P01LogArgument = q11EdgeS001G037082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P01LogArgument q11EdgeS001G037082P01LogK q11EdgeS001G037082P01LogPositive q11EdgeS001G037082P01LogValue q11EdgeS001G037082P01LogK_exact q11EdgeS001G037082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01LogArgument = N3.frac (6313484364092228104175261845378209682849) (1536706340458564627205650142847006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1536706340458564627205650142847006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536706340458564627205650142847006249999 rfl
  have hInt7 : (0 : Int) * 1536706340458564627205650142847006250000 < (6313484364092228104175261845378209682849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6313484364092228104175261845378209682848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P01LogPositive.lo = N3.frac (388415219039) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G037082P01LogPositive.hi = N3.frac (776830438079) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G037082P01LogValue.lo = N3.frac (388415219039) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G037082P01LogValue.hi = N3.frac (776830438079) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (388415219039 : Int) * 274877906944 = (388415219039 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G037082P01LogPositive.lo = q11EdgeS001G037082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (776830438079 : Int) * 549755813888 = (776830438079 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G037082P01LogPositive.hi = q11EdgeS001G037082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P01AtanMagnitude : Rat := ((79278903091418458543 : Rat) / 5323522209375000000)
def q11EdgeS001G037082P01AtanReduced : Rat := ((5323522209375000000 : Rat) / 79278903091418458543)
def q11EdgeS001G037082P01AtanRatio : Rat := ((5323522209375000000 : Rat) / 79278903091418458543)
def q11EdgeS001G037082P01AtanDown : Rat := ((36915713649 : Rat) / 549755813888)
def q11EdgeS001G037082P01AtanUp : Rat := ((73831427299 : Rat) / 1099511627776)
def q11EdgeS001G037082P01AtanIndex : Nat := 0
theorem q11EdgeS001G037082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P01AtanArgument = q11EdgeS001G037082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P01AtanArgument = N3.frac (79278903091418458543) (5323522209375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt5 : (0 : Int) * 5323522209375000000 ≤ (79278903091418458543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79278903091418458543 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P01AtanMagnitude = N3.frac (79278903091418458543) (5323522209375000000) := rfl
  have hInt8 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79278903091418458543 : Int) * 5323522209375000000 = (79278903091418458543 : Int) * 5323522209375000000 := rfl
  have hBridge11 : q11EdgeS001G037082P01AtanArgument = q11EdgeS001G037082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P01AtanMagnitude = q11EdgeS001G037082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P01AtanMagnitude = N3.frac (79278903091418458543) (5323522209375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt5 : (1 : Int) * 5323522209375000000 < (79278903091418458543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73955380882043458542 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5323522209375000000 * (79278903091418458543 : Int) = (5323522209375000000 : Int) * 1 * (79278903091418458543 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P01AtanMagnitude) = N3.frac (5323522209375000000) (79278903091418458543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P01AtanReduced = N3.frac (5323522209375000000) (79278903091418458543) := rfl
  have hInt14 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5323522209375000000 : Int) * 79278903091418458543 = (5323522209375000000 : Int) * 79278903091418458543 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P01AtanMagnitude) = q11EdgeS001G037082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P01AtanIndex_exact : atIdx q11EdgeS001G037082P01AtanReduced = q11EdgeS001G037082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P01AtanReduced = N3.frac (5323522209375000000) (79278903091418458543) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79278903091418458543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79278903091418458542 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5323522209375000000 : Int) * 8 < (1 : Int) * 79278903091418458543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36690725416418458542 rfl
  have hBridge13 : q11EdgeS001G037082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P01AtanIndex]
theorem q11EdgeS001G037082P01AtanRatio_exact : (q11EdgeS001G037082P01AtanReduced - (q11EdgeS001G037082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P01AtanReduced * ((q11EdgeS001G037082P01AtanIndex : Rat) / 4)) = q11EdgeS001G037082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P01AtanReduced = N3.frac (5323522209375000000) (79278903091418458543) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5323522209375000000 : Int) * 1 - (0 : Int) * 79278903091418458543) * (79278903091418458543 : Int) = (5323522209375000000 : Int) * 79278903091418458543 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P01AtanReduced - ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5323522209375000000) (79278903091418458543) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5323522209375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79278903091418458543 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P01AtanReduced * ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P01AtanReduced * ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5323522209375000000 : Int) * 1 * (79278903091418458543 : Int) = (5323522209375000000 : Int) * 79278903091418458543 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P01AtanReduced - ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P01AtanReduced * ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5323522209375000000) (79278903091418458543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P01AtanRatio = N3.frac (5323522209375000000) (79278903091418458543) := rfl
  have hInt35 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79278903091418458543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5323522209375000000 : Int) * 79278903091418458543 = (5323522209375000000 : Int) * 79278903091418458543 := rfl
  have hBridge38 : ((q11EdgeS001G037082P01AtanReduced - ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P01AtanReduced * ((q11EdgeS001G037082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P01AtanDown_exact : rdn q11EdgeS001G037082P01AtanRatio = q11EdgeS001G037082P01AtanDown := by
  have hBridge1 : q11EdgeS001G037082P01AtanRatio = N3.frac (5323522209375000000) (79278903091418458543) := rfl
  have hInt2 : 0 < (79278903091418458543 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73831427298 : Int) * 79278903091418458543 ≤ (5323522209375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72344767987268493186 rfl
  have hInt4 : (5323522209375000000 : Int) * 1099511627776 < ((73831427298 : Int)+1) * 79278903091418458543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6934135104149965356 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P01AtanRatio) = N3.frac (73831427298) 1099511627776 := root129_rdn_cert (73831427298 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73831427298 : Int) * 549755813888 = (36915713649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P01AtanRatio) = q11EdgeS001G037082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P01AtanUp_exact : rup q11EdgeS001G037082P01AtanRatio = q11EdgeS001G037082P01AtanUp := by
  have hBridge1 : q11EdgeS001G037082P01AtanRatio = N3.frac (5323522209375000000) (79278903091418458543) := rfl
  have hInt2 : 0 < (79278903091418458543 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73831427299 : Int)-1) * 79278903091418458543 < (5323522209375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72344767987268493185 rfl
  have hInt4 : (5323522209375000000 : Int) * 1099511627776 ≤ (73831427299 : Int) * 79278903091418458543 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6934135104149965357 rfl
  have hBridge5 : (rup q11EdgeS001G037082P01AtanRatio) = N3.frac (73831427299) 1099511627776 := root129_rup_cert (73831427299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P01AtanUp = N3.frac (73831427299) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73831427299 : Int) * 1099511627776 = (73831427299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P01AtanRatio) = q11EdgeS001G037082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P01AtanH0 : Rat := ((969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G037082P01AtanH1 : Rat := ((3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G037082P01AtanH2 : Rat := ((2118915360868915564765897389727743589570829993129812904842643332274690813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G037082P01AtanH3 : Rat := ((1001271582445852346585684228552126970763699699271 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G037082P01AtanH4 : Rat := ((3312281074712295546385175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G037082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P01AtanP1 : Rat := ((1362769914214964895201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G037082P01AtanP2 : Rat := ((1857141839089462779538381471596776912830401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G037082P01AtanP3 : Rat := ((2530857024740969331190979849413991456374032374551477463251805601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G037082P01AtanP4 : Rat := ((3448975810496592062835926263412262131245356285583285964021840811487126033692989820801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G037082P01AtanP5 : Rat := ((4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G037082P01AtanP6 : Rat := ((6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G037082P01AtanH6_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 6 0 = q11EdgeS001G037082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P01AtanH5_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 5 1 = q11EdgeS001G037082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1362769914214964895201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH6)) = q11EdgeS001G037082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P01AtanDown ^ 2) 5 0 q11EdgeS001G037082P01AtanH6 q11EdgeS001G037082P01AtanH5 q11EdgeS001G037082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0fca99815f1e96c : q11EdgeS001G037082P01AtanH4 = N3.frac (3312281074712295546385175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanH4_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 4 2 = q11EdgeS001G037082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH4 = N3.frac (3312281074712295546385175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0fca99815f1e96c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1362769914214964895201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1362769914214964895201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH5) = N3.frac (-1362769914214964895201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1362769914214964895201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312281074712295546385175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH5)) = N3.frac (3312281074712295546385175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312281074712295546385175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312281074712295546385175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH5)) = q11EdgeS001G037082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P01AtanDown ^ 2) 4 1 q11EdgeS001G037082P01AtanH5 q11EdgeS001G037082P01AtanH4 q11EdgeS001G037082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10c237fe40f39dd3 : q11EdgeS001G037082P01AtanH3 = N3.frac (1001271582445852346585684228552126970763699699271) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanH3_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 3 3 = q11EdgeS001G037082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH3 = N3.frac (1001271582445852346585684228552126970763699699271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10c237fe40f39dd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P01AtanH4 = N3.frac (3312281074712295546385175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c0fca99815f1e96c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1362769914214964895201 : Int) * (3312281074712295546385175 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-501541888449058525621299134331086464250560575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH4) = N3.frac (-501541888449058525621299134331086464250560575) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-501541888449058525621299134331086464250560575 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001271582445852346585684228552126970763699699271 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH4)) = N3.frac (1001271582445852346585684228552126970763699699271) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001271582445852346585684228552126970763699699271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001271582445852346585684228552126970763699699271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH4)) = q11EdgeS001G037082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P01AtanDown ^ 2) 3 2 q11EdgeS001G037082P01AtanH4 q11EdgeS001G037082P01AtanH3 q11EdgeS001G037082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b64dbd249a01e9c : q11EdgeS001G037082P01AtanH2 = N3.frac (2118915360868915564765897389727743589570829993129812904842643332274690813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanH2_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 2 4 = q11EdgeS001G037082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH2 = N3.frac (2118915360868915564765897389727743589570829993129812904842643332274690813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b64dbd249a01e9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P01AtanH3 = N3.frac (1001271582445852346585684228552126970763699699271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10c237fe40f39dd3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1362769914214964895201 : Int) * (1001271582445852346585684228552126970763699699271 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1364502788515616352801483170716049956822314059733230829482825731098471 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH3) = N3.frac (-1364502788515616352801483170716049956822314059733230829482825731098471) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1364502788515616352801483170716049956822314059733230829482825731098471 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118915360868915564765897389727743589570829993129812904842643332274690813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH3)) = N3.frac (2118915360868915564765897389727743589570829993129812904842643332274690813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118915360868915564765897389727743589570829993129812904842643332274690813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118915360868915564765897389727743589570829993129812904842643332274690813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH3)) = q11EdgeS001G037082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P01AtanDown ^ 2) 2 3 q11EdgeS001G037082P01AtanH3 q11EdgeS001G037082P01AtanH2 q11EdgeS001G037082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77eb9905b0e55496 : q11EdgeS001G037082P01AtanH1 = N3.frac (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanH1_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 1 5 = q11EdgeS001G037082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH1 = N3.frac (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_77eb9905b0e55496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P01AtanH2 = N3.frac (2118915360868915564765897389727743589570829993129812904842643332274690813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b64dbd249a01e9c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1362769914214964895201 : Int) * (2118915360868915564765897389727743589570829993129812904842643332274690813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2887594104560103447958258946610520475455035141300428749208237018534890032926850413561222488413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH2) = N3.frac (-2887594104560103447958258946610520475455035141300428749208237018534890032926850413561222488413) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2887594104560103447958258946610520475455035141300428749208237018534890032926850413561222488413 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH2)) = N3.frac (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH2)) = q11EdgeS001G037082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P01AtanDown ^ 2) 1 4 q11EdgeS001G037082P01AtanH2 q11EdgeS001G037082P01AtanH1 q11EdgeS001G037082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df12184ca4f500ce : q11EdgeS001G037082P01AtanH0 = N3.frac (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanH0_exact : hsum (-q11EdgeS001G037082P01AtanDown ^ 2) 0 6 = q11EdgeS001G037082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge8 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (-1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P01AtanH0 = N3.frac (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df12184ca4f500ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P01AtanH1 = N3.frac (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_77eb9905b0e55496
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1362769914214964895201 : Int) * (3203661470926750868258013335954221423425358492651533543555543331958280464376010900942286658591721 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1455284489302878844464216224130569010443397664023360411312665092506137620434200851089645768623959743998487923670410307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH1) = N3.frac (-1455284489302878844464216224130569010443397664023360411312665092506137620434200851089645768623959743998487923670410307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1455284489302878844464216224130569010443397664023360411312665092506137620434200851089645768623959743998487923670410307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH1)) = N3.frac (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P01AtanDown ^ 2)) * q11EdgeS001G037082P01AtanH1)) = q11EdgeS001G037082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P01AtanDown ^ 2) 0 5 q11EdgeS001G037082P01AtanH1 q11EdgeS001G037082P01AtanH0 q11EdgeS001G037082P01AtanH1_exact hBridge33
theorem q11EdgeS001G037082P01AtanP0_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5933743c7fd3c6f2 : q11EdgeS001G037082P01AtanP1 = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanP1_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP1 = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5933743c7fd3c6f2
  have hBridge2 : q11EdgeS001G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge10 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1362769914214964895201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01AtanP0 * (q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1362769914214964895201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1362769914214964895201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P01AtanP0 * (q11EdgeS001G037082P01AtanDown ^ 2)) = q11EdgeS001G037082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01AtanDown ^ 2) 0 q11EdgeS001G037082P01AtanP0 q11EdgeS001G037082P01AtanP1 q11EdgeS001G037082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed938742cff327f2 : q11EdgeS001G037082P01AtanP2 = N3.frac (1857141839089462779538381471596776912830401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanP2_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP2 = N3.frac (1857141839089462779538381471596776912830401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ed938742cff327f2
  have hBridge2 : q11EdgeS001G037082P01AtanP1 = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5933743c7fd3c6f2
  have hBridge3 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge10 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1362769914214964895201 : Int) * (1362769914214964895201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1857141839089462779538381471596776912830401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01AtanP1 * (q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (1857141839089462779538381471596776912830401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1857141839089462779538381471596776912830401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1857141839089462779538381471596776912830401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P01AtanP1 * (q11EdgeS001G037082P01AtanDown ^ 2)) = q11EdgeS001G037082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01AtanDown ^ 2) 1 q11EdgeS001G037082P01AtanP1 q11EdgeS001G037082P01AtanP2 q11EdgeS001G037082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5bf46df141417ac0 : q11EdgeS001G037082P01AtanP3 = N3.frac (2530857024740969331190979849413991456374032374551477463251805601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanP3_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP3 = N3.frac (2530857024740969331190979849413991456374032374551477463251805601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bf46df141417ac0
  have hBridge2 : q11EdgeS001G037082P01AtanP2 = N3.frac (1857141839089462779538381471596776912830401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ed938742cff327f2
  have hBridge3 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge10 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1857141839089462779538381471596776912830401 : Int) * (1362769914214964895201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2530857024740969331190979849413991456374032374551477463251805601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01AtanP2 * (q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (2530857024740969331190979849413991456374032374551477463251805601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2530857024740969331190979849413991456374032374551477463251805601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2530857024740969331190979849413991456374032374551477463251805601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P01AtanP2 * (q11EdgeS001G037082P01AtanDown ^ 2)) = q11EdgeS001G037082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01AtanDown ^ 2) 2 q11EdgeS001G037082P01AtanP2 q11EdgeS001G037082P01AtanP3 q11EdgeS001G037082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d754c81b4c1ba538 : q11EdgeS001G037082P01AtanP4 = N3.frac (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanP4_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP4 = N3.frac (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d754c81b4c1ba538
  have hBridge2 : q11EdgeS001G037082P01AtanP3 = N3.frac (2530857024740969331190979849413991456374032374551477463251805601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bf46df141417ac0
  have hBridge3 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge10 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2530857024740969331190979849413991456374032374551477463251805601 : Int) * (1362769914214964895201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01AtanP3 * (q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P01AtanP3 * (q11EdgeS001G037082P01AtanDown ^ 2)) = q11EdgeS001G037082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01AtanDown ^ 2) 3 q11EdgeS001G037082P01AtanP3 q11EdgeS001G037082P01AtanP4 q11EdgeS001G037082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_135bb5ef4db223ee : q11EdgeS001G037082P01AtanP5 = N3.frac (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanP5_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP5 = N3.frac (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_135bb5ef4db223ee
  have hBridge2 : q11EdgeS001G037082P01AtanP4 = N3.frac (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d754c81b4c1ba538
  have hBridge3 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge10 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3448975810496592062835926263412262131245356285583285964021840811487126033692989820801 : Int) * (1362769914214964895201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01AtanP4 * (q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P01AtanP4 * (q11EdgeS001G037082P01AtanDown ^ 2)) = q11EdgeS001G037082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01AtanDown ^ 2) 4 q11EdgeS001G037082P01AtanP4 q11EdgeS001G037082P01AtanP5 q11EdgeS001G037082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cfba013e76cd10a : q11EdgeS001G037082P01AtanP6 = N3.frac (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanP6_exact : (q11EdgeS001G037082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P01AtanP6 = N3.frac (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cfba013e76cd10a
  have hBridge2 : q11EdgeS001G037082P01AtanP5 = N3.frac (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_135bb5ef4db223ee
  have hBridge3 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36915713649 : Int) * (36915713649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1362769914214964895201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P01AtanDown ^ 2) = (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanDown) := pow_two q11EdgeS001G037082P01AtanDown
  have hBridge10 : (q11EdgeS001G037082P01AtanDown ^ 2) = N3.frac (1362769914214964895201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4700160469399929786418181778655843107214871347905192974575768791205170223559391685289346532950846734876001 : Int) * (1362769914214964895201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P01AtanP5 * (q11EdgeS001G037082P01AtanDown ^ 2)) = N3.frac (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P01AtanP5 * (q11EdgeS001G037082P01AtanDown ^ 2)) = q11EdgeS001G037082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P01AtanDown ^ 2) 5 q11EdgeS001G037082P01AtanP5 q11EdgeS001G037082P01AtanP6 q11EdgeS001G037082P01AtanP5_exact hBridge19
def q11EdgeS001G037082P01AtanSeries : QI := ⟨((140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Rat) / (5005 * 2 ^ 507)), ((140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G037082P01AtanShifted : QI := ⟨((140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Rat) / (5005 * 2 ^ 507)), ((140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G037082P01AtanPositive : QI := ⟨((60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G037082P01AtanValue : QI := ⟨((826694034467 : Rat) / 549755813888), ((206673508617 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_89613901f896025c : q11EdgeS001G037082P01AtanSeries.lo = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c978a2fe5b461f05 : q11EdgeS001G037082P01AtanSeries.hi = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanSeries_exact : atser q11EdgeS001G037082P01AtanRatio = q11EdgeS001G037082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P01AtanRatio q11EdgeS001G037082P01AtanDown q11EdgeS001G037082P01AtanUp q11EdgeS001G037082P01AtanH0 q11EdgeS001G037082P01AtanP6 q11EdgeS001G037082P01AtanSeries
    q11EdgeS001G037082P01AtanDown_exact q11EdgeS001G037082P01AtanUp_exact q11EdgeS001G037082P01AtanH0_exact q11EdgeS001G037082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01AtanDown = N3.frac (36915713649) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G037082P01AtanUp = N3.frac (73831427299) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P01AtanH0 = N3.frac (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df12184ca4f500ce
  have hBridge7 : q11EdgeS001G037082P01AtanP6 = N3.frac (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cfba013e76cd10a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36915713649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36915713649 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (36915713649 : Int) * (969410148189857088946091331843408075146721377960245245486933284388108446829257068614157874751740361645476825757489535933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (35786467439011419981766630804132287810370640049967113188209338697638493603906995940369397371613654154900124955728951225616524049517 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanH0) = N3.frac (35786467439011419981766630804132287810370640049967113188209338697638493603906995940369397371613654154900124955728951225616524049517) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36915713649 : Int) * (6405237279680711449375582824429333106026424098494566936407162040737915377550818848450888214653158721931700145080746586694971201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) = N3.frac (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) / (13 : Rat)) = N3.frac (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((35786467439011419981766630804132287810370640049967113188209338697638493603906995940369397371613654154900124955728951225616524049517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanH0) - ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) / (13 : Rat))) = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((35786467439011419981766630804132287810370640049967113188209338697638493603906995940369397371613654154900124955728951225616524049517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (236453905270592870013744775399115902778107228247458405006669986768623356734859751554884916571844853232177458691532596977565710164417622449 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140605349559412232333125987944520638398690819871156039796929755534449070260782145963055679858421896144659541333110988965463477245037741599445079013271223089 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanH0) + ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) / (13 : Rat))) = N3.frac (140605349559412232333125987944520638398690819871156039796929755534449070260782145963055679858421896144659541333110988965463477245037741599445079013271223089) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73831427299 : Int) * 549755813888 - (36915713649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G037082P01AtanUp - q11EdgeS001G037082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((140605349559412232333125987944520638398690819871156039796929755534449070260782145963055679858421896144659541333110988965463477245037741599445079013271223089 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanH0) + ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P01AtanUp - q11EdgeS001G037082P01AtanDown)) = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P01AtanSeries.lo = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89613901f896025c
  have hBridge52 : q11EdgeS001G037082P01AtanSeries.hi = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c978a2fe5b461f05
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanH0) - ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) / (13 : Rat))) = q11EdgeS001G037082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanH0) + ((q11EdgeS001G037082P01AtanDown * q11EdgeS001G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P01AtanUp - q11EdgeS001G037082P01AtanDown)) = q11EdgeS001G037082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e994b4514a1b32fd : q11EdgeS001G037082P01AtanShifted.lo = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_084a1c3196d2c787 : q11EdgeS001G037082P01AtanShifted.hi = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanShifted_exact : atanS q11EdgeS001G037082P01AtanReduced = q11EdgeS001G037082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P01AtanReduced q11EdgeS001G037082P01AtanRatio q11EdgeS001G037082P01AtanIndex q11EdgeS001G037082P01AtanSeries q11EdgeS001G037082P01AtanShifted
    q11EdgeS001G037082P01AtanIndex_exact q11EdgeS001G037082P01AtanRatio_exact q11EdgeS001G037082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01AtanSeries.lo = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89613901f896025c
  have hBridge5 : q11EdgeS001G037082P01AtanSeries.hi = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c978a2fe5b461f05
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P01AtanSeries.lo) = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P01AtanSeries.hi) = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P01AtanShifted.lo = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e994b4514a1b32fd
  have hBridge17 : q11EdgeS001G037082P01AtanShifted.hi = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_084a1c3196d2c787
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P01AtanSeries.lo) = q11EdgeS001G037082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P01AtanSeries.hi) = q11EdgeS001G037082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_09d6e2fec15a4985 : q11EdgeS001G037082P01AtanPositive.lo = N3.frac (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaa97850b0bb4d9b : q11EdgeS001G037082P01AtanPositive.hi = N3.frac (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P01AtanPositive_exact : atanP q11EdgeS001G037082P01AtanMagnitude = q11EdgeS001G037082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P01AtanMagnitude q11EdgeS001G037082P01AtanReduced q11EdgeS001G037082P01AtanShifted q11EdgeS001G037082P01AtanPositive
    q11EdgeS001G037082P01AtanReduced_exact q11EdgeS001G037082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01AtanMagnitude = N3.frac (79278903091418458543) (5323522209375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt7 : (1 : Int) * 5323522209375000000 < (79278903091418458543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73955380882043458542 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P01AtanShifted.lo = N3.frac (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e994b4514a1b32fd
  have hBridge24 : q11EdgeS001G037082P01AtanShifted.hi = N3.frac (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_084a1c3196d2c787
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (140605349561319501802648881147409419421043700408298585415098478753449324238189981113543097696398230622910612782775897875407647184929308630484487932699687729 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P01AtanShifted.hi) = N3.frac (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (140605349559412050263618929588010727815213762551910900654364004991477215124892334123070994016413198883273781012574000188820284764938068873848252411701937359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P01AtanShifted.lo) = N3.frac (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P01AtanPositive.lo = N3.frac (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09d6e2fec15a4985
  have hBridge46 : q11EdgeS001G037082P01AtanPositive.hi = N3.frac (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaa97850b0bb4d9b
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P01AtanShifted.hi) = q11EdgeS001G037082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P01AtanShifted.lo) = q11EdgeS001G037082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P01AtanValue_exact : atanI q11EdgeS001G037082P01AtanArgument = q11EdgeS001G037082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P01AtanArgument q11EdgeS001G037082P01AtanMagnitude q11EdgeS001G037082P01AtanPositive q11EdgeS001G037082P01AtanValue
    q11EdgeS001G037082P01AtanMagnitude_exact q11EdgeS001G037082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01AtanArgument = N3.frac (79278903091418458543) (5323522209375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt7 : (0 : Int) * 5323522209375000000 ≤ (79278903091418458543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79278903091418458543 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P01AtanPositive.lo = N3.frac (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09d6e2fec15a4985
  have hBridge10 : q11EdgeS001G037082P01AtanPositive.hi = N3.frac (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaa97850b0bb4d9b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1653388068934 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38405663925432108799518395017112796016658622076071394388045375892250336179950926466933144759245486358470817531466193097939391761850994522800335041705651749133473697234944 rfl
  have hInt13 : (60147411063252683330412037983663400544230738106109150198534806716410119881550912402083349723367207281953495496606336975026500640708273367239067155495389173174244980827219 : Int) * 1099511627776 < ((1653388068934 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1592675900056636462727733968781085225637016206266347973682830400037626835198966470544313278086423569605812971606165679895404060932590419172099725347148250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P01AtanPositive.lo) = N3.frac (1653388068934) 1099511627776 := root129_rdn_cert (1653388068934 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1653388068936 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38409482419633971913536805407013819524529630042746434749180854185389696503057884546929098211932017045486400705647192504691195164804447053749565648719623023354471207927807 rfl
  have hInt17 : (60147411063289065081463278453683916238731779272286248479729776304954150152069606820051291760122358749731490082214633061962937916529742486808711325058025175925183814818733 : Int) * 1099511627776 ≤ (1653388068936 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1588857405854773348709323578880061717766008239591307612547352106898266512092008390548359825399892882590229797425166273143600657979137888222869118333176976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G037082P01AtanPositive.hi) = N3.frac (1653388068936) 1099511627776 := root129_rup_cert (1653388068936 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P01AtanValue.lo = N3.frac (826694034467) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G037082P01AtanValue.hi = N3.frac (206673508617) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653388068934 : Int) * 549755813888 = (826694034467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P01AtanPositive.lo) = q11EdgeS001G037082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653388068936 : Int) * 137438953472 = (206673508617 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P01AtanPositive.hi) = q11EdgeS001G037082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P01 : EV := ⟨⟨((-428051032087 : Rat) / 1099511627776), ((-107012758021 : Rat) / 274877906944)⟩, ⟨((388415219039 : Rat) / 549755813888), ((776830438079 : Rat) / 1099511627776)⟩, ⟨((826694034467 : Rat) / 549755813888), ((206673508617 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G037082P01AtU_exact : edge q11EdgeS001G037082P01U q11EdgeS001G037082Y = q11EdgeS001G037082P01 := by
  refine q11Edge082_exact q11EdgeS001G037082P01U q11EdgeS001G037082Y q11EdgeS001G037082P01LogArgument q11EdgeS001G037082P01AtanArgument q11EdgeS001G037082P01LogValue q11EdgeS001G037082P01AtanValue q11EdgeS001G037082P01
    q11EdgeS001G037082P01LogArgument_exact q11EdgeS001G037082P01AtanArgument_exact q11EdgeS001G037082P01LogValue_exact q11EdgeS001G037082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P01U = N3.frac (79278903091418458543) (39200846170185722500) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (39200846170185722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39200846170185722499 rfl
  have hInt18 : (0 : Int) * 39200846170185722500 ≤ (79278903091418458543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79278903091418458543 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P01LogValue.lo = N3.frac (388415219039) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G037082P01LogValue.hi = N3.frac (776830438079) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (388415219039 : Int) * (549755813888 : Int) = (388415219039 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) = N3.frac (388415219039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (776830438079 : Int) * (1099511627776 : Int) = (776830438079 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) = N3.frac (776830438079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P01AtanValue.lo = N3.frac (826694034467) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G037082P01AtanValue.hi = N3.frac (206673508617) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((388415219039 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161340594849 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) - (1 : Rat)) = N3.frac (-161340594849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79278903091418458543 : Int) * (-161340594849 : Int) * (21550893091388739633104814080000 : Int) = (-12790905383745679128506265845007 : Int) * 39200846170185722500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) - (1 : Rat))) = N3.frac (-12790905383745679128506265845007) (21550893091388739633104814080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (826694034467 : Int) * (538772327284718490827620352 : Int) = (110023101321072406013203125 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.lo) = N3.frac (110023101321072406013203125) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21550893091388739633104814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12790905383745679128506265845007 : Int) * 538772327284718490827620352 + (110023101321072406013203125 : Int) * 21550893091388739633104814080000) * (21550893091388739633104814080000 : Int) = (-8389981330902782887978140845007 : Int) * 21550893091388739633104814080000 * 538772327284718490827620352 := rfl
  have hBridge57 : ((q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.lo)) = N3.frac (-8389981330902782887978140845007) (21550893091388739633104814080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((776830438079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-322681189697 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) - (1 : Rat)) = N3.frac (-322681189697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79278903091418458543 : Int) * (-322681189697 : Int) * (43101786182777479266209628160000 : Int) = (-25581810767412079353921113231471 : Int) * 39200846170185722500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25581810767412079353921113231471) (43101786182777479266209628160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134693081821179622706905088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (206673508617 : Int) * (134693081821179622706905088 : Int) = (27505775330301373517109375 : Int) * 15680338468074289 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.hi) = N3.frac (27505775330301373517109375) (134693081821179622706905088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134693081821179622706905088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25581810767412079353921113231471 : Int) * 134693081821179622706905088 + (27505775330301373517109375 : Int) * 43101786182777479266209628160000) * (43101786182777479266209628160000 : Int) = (-16779962661715639828446113231471 : Int) * 43101786182777479266209628160000 * 134693081821179622706905088 := rfl
  have hBridge77 : ((q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.hi)) = N3.frac (-16779962661715639828446113231471) (43101786182777479266209628160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21550893091388739633104814080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-428051032087 : Int) * 21550893091388739633104814080000 ≤ (-8389981330902782887978140845007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14378307311473477192410692845568 rfl
  have hInt80 : (-8389981330902782887978140845007 : Int) * 1099511627776 < ((-428051032087 : Int)+1) * 21550893091388739633104814080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7172585779915262440694121234431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.lo))) = N3.frac (-428051032087) 1099511627776 := root129_rdn_cert (-428051032087 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43101786182777479266209628160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-428051032084 : Int)-1) * 43101786182777479266209628160000 < (-16779962661715639828446113231471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41427667183596452016988832661503 rfl
  have hInt84 : (-16779962661715639828446113231471 : Int) * 1099511627776 ≤ (-428051032084 : Int) * 43101786182777479266209628160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1674118999181027249220795498496 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.hi))) = N3.frac (-428051032084) 1099511627776 := root129_rup_cert (-428051032084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P01.g.lo = N3.frac (-428051032087) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-428051032087 : Int) * 1099511627776 = (-428051032087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.lo))) = q11EdgeS001G037082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P01.g.hi = N3.frac (-107012758021) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-428051032084 : Int) * 274877906944 = (-107012758021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P01AtanValue.hi))) = q11EdgeS001G037082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P01.l.lo = N3.frac (388415219039) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (388415219039 : Int) * 549755813888 = (388415219039 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.lo) = q11EdgeS001G037082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P01.l.hi = N3.frac (776830438079) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (776830438079 : Int) * 1099511627776 = (776830438079 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P01LogValue.hi) = q11EdgeS001G037082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P01.a.lo = N3.frac (826694034467) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (826694034467 : Int) * 549755813888 = (826694034467 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G037082P01AtanValue.lo = q11EdgeS001G037082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P01.a.hi = N3.frac (206673508617) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (206673508617 : Int) * 137438953472 = (206673508617 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G037082P01AtanValue.hi = q11EdgeS001G037082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P01_exact : edge (q11EdgeS001G037082X - pinnedEdge 1) q11EdgeS001G037082Y = q11EdgeS001G037082P01 := by
  rw [q11EdgeS001G037082P01U_exact]
  exact q11EdgeS001G037082P01AtU_exact

end Li2Lean.P0.Q11Data
end
