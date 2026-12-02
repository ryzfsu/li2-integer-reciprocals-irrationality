/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082P07U : Rat := ((49950801888541918043 : Rat) / 39143966131946425625)
def q11EdgeS001G019082P07LogArgument : Rat := ((2511770755501341386001336411783328949849 : Rat) / 1532250084538968814382916735213656640625)
def q11EdgeS001G019082P07AtanArgument : Rat := ((49950801888541918043 : Rat) / 4085112751562500000)
theorem q11EdgeS001G019082P07U_exact : q11EdgeS001G019082X - pinnedEdge 7 = q11EdgeS001G019082P07U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (36 : Int) * 313151729055571405000) * (39143966131946425625 : Int) = (49950801888541918043 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 7) = N3.frac (49950801888541918043) (39143966131946425625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P07U = N3.frac (49950801888541918043) (39143966131946425625) := rfl
  have hInt9 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49950801888541918043 : Int) * 39143966131946425625 = (49950801888541918043 : Int) * 39143966131946425625 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 7) = q11EdgeS001G019082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P07LogArgument_exact : q11EdgeS001G019082P07U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P07LogArgument := by
  have hBridge1 : q11EdgeS001G019082P07U = N3.frac (49950801888541918043) (39143966131946425625) := rfl
  have hInt2 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49950801888541918043 : Int) * (49950801888541918043 : Int) * (1532250084538968814382916735213656640625 : Int) = (2495082609308362846155145005533328949849 : Int) * 39143966131946425625 * 39143966131946425625 := rfl
  have hBridge6 : (q11EdgeS001G019082P07U * q11EdgeS001G019082P07U) = N3.frac (2495082609308362846155145005533328949849) (1532250084538968814382916735213656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07U ^ 2) = (q11EdgeS001G019082P07U * q11EdgeS001G019082P07U) := pow_two q11EdgeS001G019082P07U
  have hBridge8 : (q11EdgeS001G019082P07U ^ 2) = N3.frac (2495082609308362846155145005533328949849) (1532250084538968814382916735213656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2495082609308362846155145005533328949849 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 1532250084538968814382916735213656640625) * (1532250084538968814382916735213656640625 : Int) = (2511770755501341386001336411783328949849 : Int) * 1532250084538968814382916735213656640625 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P07U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P07LogArgument = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := rfl
  have hInt23 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2511770755501341386001336411783328949849 : Int) * 1532250084538968814382916735213656640625 = (2511770755501341386001336411783328949849 : Int) * 1532250084538968814382916735213656640625 := rfl
  have hBridge26 : ((q11EdgeS001G019082P07U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P07AtanArgument_exact : q11EdgeS001G019082P07U / q11EdgeS001G019082Y = q11EdgeS001G019082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P07U = N3.frac (49950801888541918043) (39143966131946425625) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4085112751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49950801888541918043 : Int) * 62630345811114281 * (4085112751562500000 : Int) = (49950801888541918043 : Int) * 39143966131946425625 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P07U / q11EdgeS001G019082Y) = N3.frac (49950801888541918043) (4085112751562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P07AtanArgument = N3.frac (49950801888541918043) (4085112751562500000) := rfl
  have hInt10 : (4085112751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4085112751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49950801888541918043 : Int) * 4085112751562500000 = (49950801888541918043 : Int) * 4085112751562500000 := rfl
  have hBridge13 : (q11EdgeS001G019082P07U / q11EdgeS001G019082Y) = q11EdgeS001G019082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P07LogK : Int := 1
def q11EdgeS001G019082P07LogDown : Rat := ((56324869465 : Rat) / 68719476736)
def q11EdgeS001G019082P07LogUp : Rat := ((901197911441 : Rat) / 1099511627776)
def q11EdgeS001G019082P07LogY : Rat := ((-12394607271 : Rat) / 125044346201)
theorem q11EdgeS001G019082P07LogK_exact : logRed q11EdgeS001G019082P07LogArgument = q11EdgeS001G019082P07LogK := by
  have hBridge1 : q11EdgeS001G019082P07LogArgument = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := rfl
  have hInt2 : (1532250084538968814382916735213656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (36928145780270246412513723609642996399 : Int) * 2511770755501341386001336411783328949849 + (-60535181274721009474223922028210137398 : Int) * 1532250084538968814382916735213656640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P07LogArgument.num = (2511770755501341386001336411783328949849 : Int) ∧ q11EdgeS001G019082P07LogArgument.den = (1532250084538968814382916735213656640625 : Nat) := N3.canonical hInt2 (36928145780270246412513723609642996399) (-60535181274721009474223922028210137398) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2511770755501341386001336411783328949849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2511770755501341386001336411783328949849 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2511770755501341386001336411783328949849 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1532250084538968814382916735213656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1532250084538968814382916735213656640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1532250084538968814382916735213656640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2511770755501341386001336411783328949849 : Int) * 1 * (1532250084538968814382916735213656640625 : Int) = (2511770755501341386001336411783328949849 : Int) * 1532250084538968814382916735213656640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P07LogArgument / pow2z (0 : Int)) = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1532250084538968814382916735213656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532250084538968814382916735213656640624 rfl
  have hInt41 : (4 : Int) * 1532250084538968814382916735213656640625 < (2511770755501341386001336411783328949849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1406311928348148900472342294495360287046 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2511770755501341386001336411783328949849 : Int) - (Nat.log2 1532250084538968814382916735213656640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G019082P07LogDown_exact : rdn (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK) = q11EdgeS001G019082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogArgument = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := rfl
  have hInt10 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3064500169077937628765833470427313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2511770755501341386001336411783328949849 : Int) * 1 * (3064500169077937628765833470427313281250 : Int) = (2511770755501341386001336411783328949849 : Int) * 1532250084538968814382916735213656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK) = N3.frac (2511770755501341386001336411783328949849) (3064500169077937628765833470427313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3064500169077937628765833470427313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901197911440 : Int) * 3064500169077937628765833470427313281250 ≤ (2511770755501341386001336411783328949849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868912647450149451325307275465346905824 rfl
  have hInt18 : (2511770755501341386001336411783328949849 : Int) * 1099511627776 < ((901197911440 : Int)+1) * 3064500169077937628765833470427313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2195587521627788177440526194961966375425 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK)) = N3.frac (901197911440) 1099511627776 := root129_rdn_cert (901197911440 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P07LogDown = N3.frac (56324869465) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901197911440 : Int) * 68719476736 = (56324869465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK)) = q11EdgeS001G019082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P07LogUp_exact : rup (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK) = q11EdgeS001G019082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogArgument = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := rfl
  have hInt10 : (1532250084538968814382916735213656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3064500169077937628765833470427313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2511770755501341386001336411783328949849 : Int) * 1 * (3064500169077937628765833470427313281250 : Int) = (2511770755501341386001336411783328949849 : Int) * 1532250084538968814382916735213656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK) = N3.frac (2511770755501341386001336411783328949849) (3064500169077937628765833470427313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3064500169077937628765833470427313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901197911441 : Int)-1) * 3064500169077937628765833470427313281250 < (2511770755501341386001336411783328949849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868912647450149451325307275465346905823 rfl
  have hInt18 : (2511770755501341386001336411783328949849 : Int) * 1099511627776 ≤ (901197911441 : Int) * 3064500169077937628765833470427313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2195587521627788177440526194961966375426 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK)) = N3.frac (901197911441) 1099511627776 := root129_rup_cert (901197911441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P07LogUp = N3.frac (901197911441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901197911441 : Int) * 1099511627776 = (901197911441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P07LogArgument / pow2z q11EdgeS001G019082P07LogK)) = q11EdgeS001G019082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P07LogY_exact : logCoordinate q11EdgeS001G019082P07LogDown = q11EdgeS001G019082P07LogY := by
  have hBridge1 : q11EdgeS001G019082P07LogDown = N3.frac (56324869465) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56324869465 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12394607271 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P07LogDown - (1 : Rat)) = N3.frac (-12394607271) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56324869465 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125044346201 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P07LogDown + (1 : Rat)) = N3.frac (125044346201) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12394607271 : Int) * 68719476736 * (125044346201 : Int) = (-12394607271 : Int) * 68719476736 * (125044346201 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P07LogDown - (1 : Rat)) / (q11EdgeS001G019082P07LogDown + (1 : Rat))) = N3.frac (-12394607271) (125044346201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P07LogDown = ((q11EdgeS001G019082P07LogDown - (1 : Rat)) / (q11EdgeS001G019082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P07LogDown = N3.frac (-12394607271) (125044346201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt23 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12394607271 : Int) * 125044346201 = (-12394607271 : Int) * 125044346201 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P07LogDown = q11EdgeS001G019082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P07LogH0 : Rat := ((361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772 : Rat) / 359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385)
def q11EdgeS001G019082P07LogH1 : Rat := ((23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921 : Rat) / 69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155)
def q11EdgeS001G019082P07LogH2 : Rat := ((296439181725909828120618045826643338092693514389562859389253817422432 : Rat) / 1471787433580044928813799860021828335661226636935198698865977430722385)
def q11EdgeS001G019082P07LogH3 : Rat := ((2710076534425914805583194202955391299305592151 : Rat) / 18825519336186357795848079504574954576233909677)
def q11EdgeS001G019082P07LogH4 : Rat := ((173379610289811909063380 : Rat) / 1547972763166718770107699)
def q11EdgeS001G019082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P07LogP1 : Rat := ((153626289402326067441 : Rat) / 15636088516835543132401)
def q11EdgeS001G019082P07LogP2 : Rat := ((23601036795527242579715377440540080288481 : Rat) / 244487264106316335011014019539934475016024801)
def q11EdgeS001G019082P07LogP3 : Rat := ((3625739708944614397399276037703826453208883786615961541447121 : Rat) / 3822824502805311503412467168887865806912276979052464152898642677201)
def q11EdgeS001G019082P07LogP4 : Rat := ((557008937823830815072784671940863645256317898367555248973625685255285720181287361 : Rat) / 59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601)
def q11EdgeS001G019082P07LogP5 : Rat := ((85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201 : Rat) / 934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001)
def q11EdgeS001G019082P07LogP6 : Rat := ((13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641 : Rat) / 14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401)
theorem q11EdgeS001G019082P07LogH6_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 6 0 = q11EdgeS001G019082P07LogH6 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P07LogH5_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 5 1 = q11EdgeS001G019082P07LogH5 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153626289402326067441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15636088516835543132401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH6)) = q11EdgeS001G019082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 5 0 q11EdgeS001G019082P07LogH6 q11EdgeS001G019082P07LogH5 q11EdgeS001G019082P07LogH6_exact hBridge32
theorem q11EdgeS001G019082P07LogH4_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 4 2 = q11EdgeS001G019082P07LogH4 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH4 = N3.frac (173379610289811909063380) (1547972763166718770107699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (171996973685190974456411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153626289402326067441 : Int) * (1 : Int) * (171996973685190974456411 : Int) = (153626289402326067441 : Int) * 15636088516835543132401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH5) = N3.frac (153626289402326067441) (171996973685190974456411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (171996973685190974456411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1547972763166718770107699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 171996973685190974456411 + (153626289402326067441 : Int) * 9) * (1547972763166718770107699 : Int) = (173379610289811909063380 : Int) * 9 * 171996973685190974456411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH5)) = N3.frac (173379610289811909063380) (1547972763166718770107699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1547972763166718770107699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1547972763166718770107699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173379610289811909063380 : Int) * 1547972763166718770107699 = (173379610289811909063380 : Int) * 1547972763166718770107699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH5)) = q11EdgeS001G019082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 4 1 q11EdgeS001G019082P07LogH5 q11EdgeS001G019082P07LogH4 q11EdgeS001G019082P07LogH5_exact hBridge32
theorem q11EdgeS001G019082P07LogH3_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 3 3 = q11EdgeS001G019082P07LogH3 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH3 = N3.frac (2710076534425914805583194202955391299305592151) (18825519336186357795848079504574954576233909677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P07LogH4 = N3.frac (173379610289811909063380) (1547972763166718770107699) := rfl
  have hInt19 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1547972763166718770107699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2689359905169479685121154214939279225176272811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153626289402326067441 : Int) * (173379610289811909063380 : Int) * (2689359905169479685121154214939279225176272811 : Int) = (2959518465205017208862855430873153447045620 : Int) * 15636088516835543132401 * 1547972763166718770107699 := rfl
  have hBridge23 : ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH4) = N3.frac (2959518465205017208862855430873153447045620) (2689359905169479685121154214939279225176272811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2689359905169479685121154214939279225176272811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18825519336186357795848079504574954576233909677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2689359905169479685121154214939279225176272811 + (2959518465205017208862855430873153447045620 : Int) * 7) * (18825519336186357795848079504574954576233909677 : Int) = (2710076534425914805583194202955391299305592151 : Int) * 7 * 2689359905169479685121154214939279225176272811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH4)) = N3.frac (2710076534425914805583194202955391299305592151) (18825519336186357795848079504574954576233909677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18825519336186357795848079504574954576233909677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18825519336186357795848079504574954576233909677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2710076534425914805583194202955391299305592151 : Int) * 18825519336186357795848079504574954576233909677 = (2710076534425914805583194202955391299305592151 : Int) * 18825519336186357795848079504574954576233909677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH4)) = q11EdgeS001G019082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 3 2 q11EdgeS001G019082P07LogH4 q11EdgeS001G019082P07LogH3 q11EdgeS001G019082P07LogH4_exact hBridge32
theorem q11EdgeS001G019082P07LogH2_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 2 4 = q11EdgeS001G019082P07LogH2 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH2 = N3.frac (296439181725909828120618045826643338092693514389562859389253817422432) (1471787433580044928813799860021828335661226636935198698865977430722385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P07LogH3 = N3.frac (2710076534425914805583194202955391299305592151) (18825519336186357795848079504574954576233909677) := rfl
  have hInt19 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18825519336186357795848079504574954576233909677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (294357486716008985762759972004365667132245327387039739773195486144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153626289402326067441 : Int) * (2710076534425914805583194202955391299305592151 : Int) * (294357486716008985762759972004365667132245327387039739773195486144477 : Int) = (416339001980168471571614764455534192089637400504623923211666255591 : Int) * 15636088516835543132401 * 18825519336186357795848079504574954576233909677 := rfl
  have hBridge23 : ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH3) = N3.frac (416339001980168471571614764455534192089637400504623923211666255591) (294357486716008985762759972004365667132245327387039739773195486144477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (294357486716008985762759972004365667132245327387039739773195486144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1471787433580044928813799860021828335661226636935198698865977430722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 294357486716008985762759972004365667132245327387039739773195486144477 + (416339001980168471571614764455534192089637400504623923211666255591 : Int) * 5) * (1471787433580044928813799860021828335661226636935198698865977430722385 : Int) = (296439181725909828120618045826643338092693514389562859389253817422432 : Int) * 5 * 294357486716008985762759972004365667132245327387039739773195486144477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH3)) = N3.frac (296439181725909828120618045826643338092693514389562859389253817422432) (1471787433580044928813799860021828335661226636935198698865977430722385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1471787433580044928813799860021828335661226636935198698865977430722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1471787433580044928813799860021828335661226636935198698865977430722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296439181725909828120618045826643338092693514389562859389253817422432 : Int) * 1471787433580044928813799860021828335661226636935198698865977430722385 = (296439181725909828120618045826643338092693514389562859389253817422432 : Int) * 1471787433580044928813799860021828335661226636935198698865977430722385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH3)) = q11EdgeS001G019082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 2 3 q11EdgeS001G019082P07LogH3 q11EdgeS001G019082P07LogH2 q11EdgeS001G019082P07LogH3_exact hBridge32
theorem q11EdgeS001G019082P07LogH1_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 1 5 = q11EdgeS001G019082P07LogH1 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH1 = N3.frac (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921) (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P07LogH2 = N3.frac (296439181725909828120618045826643338092693514389562859389253817422432) (1471787433580044928813799860021828335661226636935198698865977430722385) := rfl
  have hInt19 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1471787433580044928813799860021828335661226636935198698865977430722385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23012998589423795160671392966997114944874032864069243569303266610937287991583011535129496385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153626289402326067441 : Int) * (296439181725909828120618045826643338092693514389562859389253817422432 : Int) * (23012998589423795160671392966997114944874032864069243569303266610937287991583011535129496385 : Int) = (45540851522013352262011647052319647545604578866171017599838441362841504933812077618236512 : Int) * 15636088516835543132401 * 1471787433580044928813799860021828335661226636935198698865977430722385 := rfl
  have hBridge23 : ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH2) = N3.frac (45540851522013352262011647052319647545604578866171017599838441362841504933812077618236512) (23012998589423795160671392966997114944874032864069243569303266610937287991583011535129496385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23012998589423795160671392966997114944874032864069243569303266610937287991583011535129496385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23012998589423795160671392966997114944874032864069243569303266610937287991583011535129496385 + (45540851522013352262011647052319647545604578866171017599838441362841504933812077618236512 : Int) * 3) * (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 : Int) = (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921 : Int) * 3 * 23012998589423795160671392966997114944874032864069243569303266610937287991583011535129496385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH2)) = N3.frac (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921) (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921 : Int) * 69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 = (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921 : Int) * 69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH2)) = q11EdgeS001G019082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 1 4 q11EdgeS001G019082P07LogH2 q11EdgeS001G019082P07LogH1 q11EdgeS001G019082P07LogH2_exact hBridge32
theorem q11EdgeS001G019082P07LogH0_exact : hsum (q11EdgeS001G019082P07LogY ^ 2) 0 6 = q11EdgeS001G019082P07LogH0 := by
  have hBridge1 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt2 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge6 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge8 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P07LogH0 = N3.frac (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772) (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P07LogH1 = N3.frac (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921) (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155) := rfl
  have hInt19 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153626289402326067441 : Int) * (23149621143989835217457427908154073887510846600667756622102781935025812506384447767984205921 : Int) * (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) = (1185463465806929691929982226843999084230828765064812762962695737210850963530181013476399047343537573665025839387 : Int) * 15636088516835543132401 * 69038995768271385482014178900991344834622098592207730707909799832811863974749034605388489155 := rfl
  have hBridge23 : ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH1) = N3.frac (1185463465806929691929982226843999084230828765064812762962695737210850963530181013476399047343537573665025839387) (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 + (1185463465806929691929982226843999084230828765064812762962695737210850963530181013476399047343537573665025839387 : Int) * 1) * (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) = (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772 : Int) * 1 * 359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH1)) = N3.frac (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772) (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772 : Int) * 359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 = (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772 : Int) * 359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P07LogY ^ 2) * q11EdgeS001G019082P07LogH1)) = q11EdgeS001G019082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 0 5 q11EdgeS001G019082P07LogH1 q11EdgeS001G019082P07LogH0 q11EdgeS001G019082P07LogH1_exact hBridge32
theorem q11EdgeS001G019082P07LogP0_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P07LogP0 := by
  have hBridge1 : q11EdgeS001G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P07LogP1_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P07LogP1 := by
  have hBridge1 : q11EdgeS001G019082P07LogP1 = N3.frac (153626289402326067441) (15636088516835543132401) := rfl
  have hBridge2 : q11EdgeS001G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt4 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge8 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge10 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (153626289402326067441 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 1 * 15636088516835543132401 := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogP0 * (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153626289402326067441 : Int) * 15636088516835543132401 = (153626289402326067441 : Int) * 15636088516835543132401 := rfl
  have hBridge19 : (q11EdgeS001G019082P07LogP0 * (q11EdgeS001G019082P07LogY ^ 2)) = q11EdgeS001G019082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 0 q11EdgeS001G019082P07LogP0 q11EdgeS001G019082P07LogP1 q11EdgeS001G019082P07LogP0_exact hBridge19
theorem q11EdgeS001G019082P07LogP2_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P07LogP2 := by
  have hBridge1 : q11EdgeS001G019082P07LogP2 = N3.frac (23601036795527242579715377440540080288481) (244487264106316335011014019539934475016024801) := rfl
  have hBridge2 : q11EdgeS001G019082P07LogP1 = N3.frac (153626289402326067441) (15636088516835543132401) := rfl
  have hBridge3 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt4 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge8 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge10 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge9.trans hBridge8
  have hInt11 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244487264106316335011014019539934475016024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153626289402326067441 : Int) * (153626289402326067441 : Int) * (244487264106316335011014019539934475016024801 : Int) = (23601036795527242579715377440540080288481 : Int) * 15636088516835543132401 * 15636088516835543132401 := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogP1 * (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (23601036795527242579715377440540080288481) (244487264106316335011014019539934475016024801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244487264106316335011014019539934475016024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244487264106316335011014019539934475016024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23601036795527242579715377440540080288481 : Int) * 244487264106316335011014019539934475016024801 = (23601036795527242579715377440540080288481 : Int) * 244487264106316335011014019539934475016024801 := rfl
  have hBridge19 : (q11EdgeS001G019082P07LogP1 * (q11EdgeS001G019082P07LogY ^ 2)) = q11EdgeS001G019082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 1 q11EdgeS001G019082P07LogP1 q11EdgeS001G019082P07LogP2 q11EdgeS001G019082P07LogP1_exact hBridge19
theorem q11EdgeS001G019082P07LogP3_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P07LogP3 := by
  have hBridge1 : q11EdgeS001G019082P07LogP3 = N3.frac (3625739708944614397399276037703826453208883786615961541447121) (3822824502805311503412467168887865806912276979052464152898642677201) := rfl
  have hBridge2 : q11EdgeS001G019082P07LogP2 = N3.frac (23601036795527242579715377440540080288481) (244487264106316335011014019539934475016024801) := rfl
  have hBridge3 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt4 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge8 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge10 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge9.trans hBridge8
  have hInt11 : (244487264106316335011014019539934475016024801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3822824502805311503412467168887865806912276979052464152898642677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23601036795527242579715377440540080288481 : Int) * (153626289402326067441 : Int) * (3822824502805311503412467168887865806912276979052464152898642677201 : Int) = (3625739708944614397399276037703826453208883786615961541447121 : Int) * 244487264106316335011014019539934475016024801 * 15636088516835543132401 := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogP2 * (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (3625739708944614397399276037703826453208883786615961541447121) (3822824502805311503412467168887865806912276979052464152898642677201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3822824502805311503412467168887865806912276979052464152898642677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3822824502805311503412467168887865806912276979052464152898642677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3625739708944614397399276037703826453208883786615961541447121 : Int) * 3822824502805311503412467168887865806912276979052464152898642677201 = (3625739708944614397399276037703826453208883786615961541447121 : Int) * 3822824502805311503412467168887865806912276979052464152898642677201 := rfl
  have hBridge19 : (q11EdgeS001G019082P07LogP2 * (q11EdgeS001G019082P07LogY ^ 2)) = q11EdgeS001G019082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 2 q11EdgeS001G019082P07LogP2 q11EdgeS001G019082P07LogP3 q11EdgeS001G019082P07LogP2_exact hBridge19
theorem q11EdgeS001G019082P07LogP4_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P07LogP4 := by
  have hBridge1 : q11EdgeS001G019082P07LogP4 = N3.frac (557008937823830815072784671940863645256317898367555248973625685255285720181287361) (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601) := rfl
  have hBridge2 : q11EdgeS001G019082P07LogP3 = N3.frac (3625739708944614397399276037703826453208883786615961541447121) (3822824502805311503412467168887865806912276979052464152898642677201) := rfl
  have hBridge3 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt4 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge8 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge10 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge9.trans hBridge8
  have hInt11 : (3822824502805311503412467168887865806912276979052464152898642677201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3625739708944614397399276037703826453208883786615961541447121 : Int) * (153626289402326067441 : Int) * (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 : Int) = (557008937823830815072784671940863645256317898367555248973625685255285720181287361 : Int) * 3822824502805311503412467168887865806912276979052464152898642677201 * 15636088516835543132401 := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogP3 * (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (557008937823830815072784671940863645256317898367555248973625685255285720181287361) (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557008937823830815072784671940863645256317898367555248973625685255285720181287361 : Int) * 59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 = (557008937823830815072784671940863645256317898367555248973625685255285720181287361 : Int) * 59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 := rfl
  have hBridge19 : (q11EdgeS001G019082P07LogP3 * (q11EdgeS001G019082P07LogY ^ 2)) = q11EdgeS001G019082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 3 q11EdgeS001G019082P07LogP3 q11EdgeS001G019082P07LogP4 q11EdgeS001G019082P07LogP3_exact hBridge19
theorem q11EdgeS001G019082P07LogP5_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P07LogP5 := by
  have hBridge1 : q11EdgeS001G019082P07LogP5 = N3.frac (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201) (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001) := rfl
  have hBridge2 : q11EdgeS001G019082P07LogP4 = N3.frac (557008937823830815072784671940863645256317898367555248973625685255285720181287361) (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601) := rfl
  have hBridge3 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt4 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge8 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge10 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge9.trans hBridge8
  have hInt11 : (59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557008937823830815072784671940863645256317898367555248973625685255285720181287361 : Int) * (153626289402326067441 : Int) * (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 : Int) = (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201 : Int) * 59774022310191675742003618096096402454218267179400632647540952236200748030085744247089601 * 15636088516835543132401 := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogP4 * (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201) (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201 : Int) * 934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 = (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201 : Int) * 934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 := rfl
  have hBridge19 : (q11EdgeS001G019082P07LogP4 * (q11EdgeS001G019082P07LogY ^ 2)) = q11EdgeS001G019082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 4 q11EdgeS001G019082P07LogP4 q11EdgeS001G019082P07LogP5 q11EdgeS001G019082P07LogP4_exact hBridge19
theorem q11EdgeS001G019082P07LogP6_exact : (q11EdgeS001G019082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P07LogP6 := by
  have hBridge1 : q11EdgeS001G019082P07LogP6 = N3.frac (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641) (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401) := rfl
  have hBridge2 : q11EdgeS001G019082P07LogP5 = N3.frac (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201) (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001) := rfl
  have hBridge3 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hInt4 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge8 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge10 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge9.trans hBridge8
  have hInt11 : (934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85571216281806079367627506328304474522691539835665125412249589805708036302451506472414202547886913201 : Int) * (153626289402326067441 : Int) * (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 : Int) = (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641 : Int) * 934631903849459624665603362959011731835204179138310618858180494524210508765194826753747949555950726547253262001 * 15636088516835543132401 := rfl
  have hBridge15 : (q11EdgeS001G019082P07LogP5 * (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641) (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641 : Int) * 14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 = (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641 : Int) * 14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 := rfl
  have hBridge19 : (q11EdgeS001G019082P07LogP5 * (q11EdgeS001G019082P07LogY ^ 2)) = q11EdgeS001G019082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07LogY ^ 2) 5 q11EdgeS001G019082P07LogP5 q11EdgeS001G019082P07LogP6 q11EdgeS001G019082P07LogP5_exact hBridge19
def q11EdgeS001G019082P07LogPositive : QI := ⟨((543434376437 : Rat) / 1099511627776), ((67929297055 : Rat) / 137438953472)⟩
theorem q11EdgeS001G019082P07LogPositive_exact : logPos q11EdgeS001G019082P07LogArgument q11EdgeS001G019082P07LogK = q11EdgeS001G019082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P07LogArgument q11EdgeS001G019082P07LogK q11EdgeS001G019082P07LogDown q11EdgeS001G019082P07LogUp q11EdgeS001G019082P07LogY q11EdgeS001G019082P07LogH0 q11EdgeS001G019082P07LogP6 q11EdgeS001G019082P07LogPositive
    q11EdgeS001G019082P07LogDown_exact q11EdgeS001G019082P07LogUp_exact q11EdgeS001G019082P07LogY_exact q11EdgeS001G019082P07LogH0_exact q11EdgeS001G019082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07LogDown = N3.frac (56324869465) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G019082P07LogUp = N3.frac (901197911441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P07LogY = N3.frac (-12394607271) (125044346201) := rfl
  have hBridge7 : q11EdgeS001G019082P07LogH0 = N3.frac (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772) (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385) := rfl
  have hBridge8 : q11EdgeS001G019082P07LogP6 = N3.frac (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641) (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56324869465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56324869464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125044346201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125044346200 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12394607271 : Int) * 1 < (0 : Int) * 125044346201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394607270 rfl
  have hBridge16 : q11EdgeS001G019082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082P07LogY) = N3.frac (12394607271) (125044346201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12394607271) (125044346201))
  have hInt18 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12394607271 : Int) * (361018746447848885188187276966063515840784437733314401023362186129031896838130189313669359626384567294357531709772 : Int) * (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) = (-4474685579689813214662750226393261673688010470272985433853174793061354092740810354511812744515100001228832659803553092952212 : Int) * 125044346201 * 359833282982041955496257294739219516756553608968249588260399490391821045874600008300192960579041029720692505870385 := rfl
  have hBridge22 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0) = N3.frac (-4474685579689813214662750226393261673688010470272985433853174793061354092740810354511812744515100001228832659803553092952212) (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4474685579689813214662750226393261673688010470272985433853174793061354092740810354511812744515100001228832659803553092952212 : Int) * (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) = (-8949371159379626429325500452786523347376020940545970867706349586122708185481620709023625489030200002457665319607106185904424 : Int) * 1 * 44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) = N3.frac (-8949371159379626429325500452786523347376020940545970867706349586122708185481620709023625489030200002457665319607106185904424) (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1827396472218947022191574521371065442352500073116568074249331420153924228350103316141167832911747892980785131367276326975638082815352873630820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12394607271 : Int) * (13145988437017777123690390480485334826224227860647365804567444927323608030318784041992255874978775727102125361546839188641 : Int) * (1827396472218947022191574521371065442352500073116568074249331420153924228350103316141167832911747892980785131367276326975638082815352873630820601 : Int) = (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * 125044346201 * 14613987179248677098623798828518659114905120068528639755331879054589293772448178247732080626161215534866173068386279058390980685194401 := rfl
  have hBridge32 : ((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) = N3.frac (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711) (1827396472218947022191574521371065442352500073116568074249331420153924228350103316141167832911747892980785131367276326975638082815352873630820601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125044346201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12394607271 : Int) * (-12394607271 : Int) * (15636088516835543132401 : Int) = (153626289402326067441 : Int) * 125044346201 * 125044346201 := rfl
  have hBridge37 : (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) = N3.frac (153626289402326067441) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082P07LogY ^ 2) = (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogY) := pow_two q11EdgeS001G019082P07LogY
  have hBridge39 : (q11EdgeS001G019082P07LogY ^ 2) = N3.frac (153626289402326067441) (15636088516835543132401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15636088516835543132401 - (153626289402326067441 : Int) * 1) * (15636088516835543132401 : Int) = (15482462227433217064960 : Int) * 1 * 15636088516835543132401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2)) = N3.frac (15482462227433217064960) (15636088516835543132401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1827396472218947022191574521371065442352500073116568074249331420153924228350103316141167832911747892980785131367276326975638082815352873630820601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15636088516835543132401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1809442100894454578318436965669841086579524799895900764721538525085236700291539369106818947370641826978500568066126870129751297488816759069736960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15482462227433217064960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * 15636088516835543132401 * (1809442100894454578318436965669841086579524799895900764721538525085236700291539369106818947370641826978500568066126870129751297488816759069736960 : Int) = (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * 1827396472218947022191574521371065442352500073116568074249331420153924228350103316141167832911747892980785131367276326975638082815352873630820601 * (15482462227433217064960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))) = N3.frac (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711) (1809442100894454578318436965669841086579524799895900764721538525085236700291539369106818947370641826978500568066126870129751297488816759069736960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1809442100894454578318436965669841086579524799895900764721538525085236700291539369106818947370641826978500568066126870129751297488816759069736960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * (904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 : Int) = (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * 1 * 1809442100894454578318436965669841086579524799895900764721538525085236700291539369106818947370641826978500568066126870129751297488816759069736960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2)))) = N3.frac (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711) (904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G019082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G019082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G019082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901197911441 : Int) * 68719476736 - (56324869465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G019082P07LogUp - q11EdgeS001G019082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901197911440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56324869465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (901197911440 : Int) = (1 : Int) * 1099511627776 * (56324869465 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082P07LogUp - q11EdgeS001G019082P07LogDown) / q11EdgeS001G019082P07LogDown) = N3.frac (1) (901197911440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8949371159379626429325500452786523347376020940545970867706349586122708185481620709023625489030200002457665319607106185904424 : Int) * 904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 - (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * 44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385) * (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) = (-13855830093450074656248383568301041659179790706583417204446361002798890416530638770589031294772540572963717078775171866282710740115606274735009051 : Int) * 44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 * 904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) = N3.frac (-13855830093450074656248383568301041659179790706583417204446361002798890416530638770589031294772540572963717078775171866282710740115606274735009051) (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13855830093450074656248383568301041659179790706583417204446361002798890416530638770589031294772540572963717078775171866282710740115606274735009051 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960) * (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 : Int) = (3283619212672801384119637778825126427783882506228991512057923551780865209904599146973113886746919089745600295398458687687491297171142709936529443472026292915157 : Int) * 69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogK : Rat) * L2.lo)) = N3.frac (3283619212672801384119637778825126427783882506228991512057923551780865209904599146973113886746919089745600295398458687687491297171142709936529443472026292915157) (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8949371159379626429325500452786523347376020940545970867706349586122708185481620709023625489030200002457665319607106185904424 : Int) * 904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 + (162939363865942465893550380202252714645988336117940614968288417906097258662543189134755983993704400597818314765781956814597479208711 : Int) * 44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385) * (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) = (-13855830093424981994213028428553434900628643788527935000684198148093774000173099792754999643645788151428686601083107845808780318766158262936867557 : Int) * 44995117611848855948981031923142661265842410115441779931409099215118843999181386270286802097748751944977804037522646773157385 * 904721050447227289159218482834920543289762399947950382360769262542618350145769684553409473685320913489250284033063435064875648744408379534868480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) = N3.frac (-13855830093424981994213028428553434900628643788527935000684198148093774000173099792754999643645788151428686601083107845808780318766158262936867557) (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901197911440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13855830093424981994213028428553434900628643788527935000684198148093774000173099792754999643645788151428686601083107845808780318766158262936867557 : Int) * 901197911440 + (1 : Int) * 69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960) * (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) = (-13855830093347680970764002645195079469974951902256255355349941336334801518442797911263075681724658058808584567151709421893957708866129903242515173 : Int) * 69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 * 901197911440 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogUp - q11EdgeS001G019082P07LogDown) / q11EdgeS001G019082P07LogDown)) = N3.frac (-13855830093347680970764002645195079469974951902256255355349941336334801518442797911263075681724658058808584567151709421893957708866129903242515173) (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13855830093347680970764002645195079469974951902256255355349941336334801518442797911263075681724658058808584567151709421893957708866129903242515173 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960) * (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 : Int) = (3283619212682566406927144763916373861491129155733219220009443648679905534833800281897214498053024396358162955720384056447354702696352351964621761334853541033003 : Int) * 69663520884436501265259823178288881833311704795992179441779233215781612961224265710612529473769710338672271870545884499995424953319445224184872960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogUp - q11EdgeS001G019082P07LogDown) / q11EdgeS001G019082P07LogDown)) + ((q11EdgeS001G019082P07LogK : Rat) * L2.hi)) = N3.frac (3283619212682566406927144763916373861491129155733219220009443648679905534833800281897214498053024396358162955720384056447354702696352351964621761334853541033003) (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543434376437 : Int) * 6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 ≤ (3283619212672801384119637778825126427783882506228991512057923551780865209904599146973113886746919089745600295398458687687491297171142709936529443472026292915157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6397953889504954654379772980264324677282819521168884482200174089989683803156553187012397030196172557069382717729939574765272508732001910127006444215249332600832 rfl
  have hInt115 : (3283619212672801384119637778825126427783882506228991512057923551780865209904599146973113886746919089745600295398458687687491297171142709936529443472026292915157 : Int) * 1099511627776 < ((543434376437 : Int)+1) * 6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245677176286795420508439526820415182614002911920579652185815405839098560851803451954404562990178297677652487209510164690467938628937613968993555784750667399167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogK : Rat) * L2.lo))) = N3.frac (543434376437) 1099511627776 := root129_rdn_cert (543434376437 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543434376440 : Int)-1) * 6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 < (3283619212682566406927144763916373861491129155733219220009443648679905534833800281897214498053024396358162955720384056447354702696352351964621761334853541033003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3847447880273225194770977691932258801004725218527356448469272693502010890844305259051308924273818068932442695397511560291837323968169195292995503754737067491327 rfl
  have hInt119 : (3283619212682566406927144763916373861491129155733219220009443648679905534833800281897214498053024396358162955720384056447354702696352351964621761334853541033003 : Int) * 1099511627776 ≤ (543434376440 : Int) * 6643631065791750074888212507084739859896822433089464134385989495828782364008356638966801593186350854747035204939449739455740447360939524096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2796183185518524880117234815152481058892097214562107685916716802326771473164051379915492668912532785814592509541938179163903123392770328803004496245262932508672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogUp - q11EdgeS001G019082P07LogDown) / q11EdgeS001G019082P07LogDown)) + ((q11EdgeS001G019082P07LogK : Rat) * L2.hi))) = N3.frac (543434376440) 1099511627776 := root129_rup_cert (543434376440 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082P07LogPositive.lo = N3.frac (543434376437) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G019082P07LogPositive.hi = N3.frac (67929297055) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543434376437 : Int) * 1099511627776 = (543434376437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogK : Rat) * L2.lo))) = q11EdgeS001G019082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543434376440 : Int) * 137438953472 = (67929297055 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082P07LogY * q11EdgeS001G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P07LogY) * q11EdgeS001G019082P07LogP6) / ((1 : Rat) - (q11EdgeS001G019082P07LogY ^ 2))))) + ((q11EdgeS001G019082P07LogUp - q11EdgeS001G019082P07LogDown) / q11EdgeS001G019082P07LogDown)) + ((q11EdgeS001G019082P07LogK : Rat) * L2.hi))) = q11EdgeS001G019082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082P07LogValue : QI := ⟨((543434376437 : Rat) / 1099511627776), ((67929297055 : Rat) / 137438953472)⟩
theorem q11EdgeS001G019082P07LogValue_exact : logI q11EdgeS001G019082P07LogArgument = q11EdgeS001G019082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P07LogArgument q11EdgeS001G019082P07LogK q11EdgeS001G019082P07LogPositive q11EdgeS001G019082P07LogValue q11EdgeS001G019082P07LogK_exact q11EdgeS001G019082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07LogArgument = N3.frac (2511770755501341386001336411783328949849) (1532250084538968814382916735213656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1532250084538968814382916735213656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532250084538968814382916735213656640624 rfl
  have hInt7 : (0 : Int) * 1532250084538968814382916735213656640625 < (2511770755501341386001336411783328949849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2511770755501341386001336411783328949848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P07LogPositive.lo = N3.frac (543434376437) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G019082P07LogPositive.hi = N3.frac (67929297055) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G019082P07LogValue.lo = N3.frac (543434376437) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G019082P07LogValue.hi = N3.frac (67929297055) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543434376437 : Int) * 1099511627776 = (543434376437 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G019082P07LogPositive.lo = q11EdgeS001G019082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67929297055 : Int) * 137438953472 = (67929297055 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G019082P07LogPositive.hi = q11EdgeS001G019082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P07AtanMagnitude : Rat := ((49950801888541918043 : Rat) / 4085112751562500000)
def q11EdgeS001G019082P07AtanReduced : Rat := ((4085112751562500000 : Rat) / 49950801888541918043)
def q11EdgeS001G019082P07AtanRatio : Rat := ((4085112751562500000 : Rat) / 49950801888541918043)
def q11EdgeS001G019082P07AtanDown : Rat := ((89921058347 : Rat) / 1099511627776)
def q11EdgeS001G019082P07AtanUp : Rat := ((22480264587 : Rat) / 274877906944)
def q11EdgeS001G019082P07AtanIndex : Nat := 0
theorem q11EdgeS001G019082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P07AtanArgument = q11EdgeS001G019082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P07AtanArgument = N3.frac (49950801888541918043) (4085112751562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4085112751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4085112751562499999 rfl
  have hInt5 : (0 : Int) * 4085112751562500000 ≤ (49950801888541918043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49950801888541918043 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P07AtanMagnitude = N3.frac (49950801888541918043) (4085112751562500000) := rfl
  have hInt8 : (4085112751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4085112751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49950801888541918043 : Int) * 4085112751562500000 = (49950801888541918043 : Int) * 4085112751562500000 := rfl
  have hBridge11 : q11EdgeS001G019082P07AtanArgument = q11EdgeS001G019082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P07AtanMagnitude = q11EdgeS001G019082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P07AtanMagnitude = N3.frac (49950801888541918043) (4085112751562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4085112751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4085112751562499999 rfl
  have hInt5 : (1 : Int) * 4085112751562500000 < (49950801888541918043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45865689136979418042 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4085112751562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4085112751562500000 * (49950801888541918043 : Int) = (4085112751562500000 : Int) * 1 * (49950801888541918043 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P07AtanMagnitude) = N3.frac (4085112751562500000) (49950801888541918043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P07AtanReduced = N3.frac (4085112751562500000) (49950801888541918043) := rfl
  have hInt14 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4085112751562500000 : Int) * 49950801888541918043 = (4085112751562500000 : Int) * 49950801888541918043 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P07AtanMagnitude) = q11EdgeS001G019082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P07AtanIndex_exact : atIdx q11EdgeS001G019082P07AtanReduced = q11EdgeS001G019082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P07AtanReduced = N3.frac (4085112751562500000) (49950801888541918043) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49950801888541918043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49950801888541918042 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4085112751562500000 : Int) * 8 < (1 : Int) * 49950801888541918043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17269899876041918042 rfl
  have hBridge13 : q11EdgeS001G019082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P07AtanIndex]
theorem q11EdgeS001G019082P07AtanRatio_exact : (q11EdgeS001G019082P07AtanReduced - (q11EdgeS001G019082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P07AtanReduced * ((q11EdgeS001G019082P07AtanIndex : Rat) / 4)) = q11EdgeS001G019082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P07AtanReduced = N3.frac (4085112751562500000) (49950801888541918043) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4085112751562500000 : Int) * 1 - (0 : Int) * 49950801888541918043) * (49950801888541918043 : Int) = (4085112751562500000 : Int) * 49950801888541918043 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P07AtanReduced - ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4085112751562500000) (49950801888541918043) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4085112751562500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49950801888541918043 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P07AtanReduced * ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P07AtanReduced * ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4085112751562500000 : Int) * 1 * (49950801888541918043 : Int) = (4085112751562500000 : Int) * 49950801888541918043 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P07AtanReduced - ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P07AtanReduced * ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4085112751562500000) (49950801888541918043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P07AtanRatio = N3.frac (4085112751562500000) (49950801888541918043) := rfl
  have hInt35 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49950801888541918043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4085112751562500000 : Int) * 49950801888541918043 = (4085112751562500000 : Int) * 49950801888541918043 := rfl
  have hBridge38 : ((q11EdgeS001G019082P07AtanReduced - ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P07AtanReduced * ((q11EdgeS001G019082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P07AtanDown_exact : rdn q11EdgeS001G019082P07AtanRatio = q11EdgeS001G019082P07AtanDown := by
  have hBridge1 : q11EdgeS001G019082P07AtanRatio = N3.frac (4085112751562500000) (49950801888541918043) := rfl
  have hInt2 : 0 < (49950801888541918043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89921058347 : Int) * 49950801888541918043 ≤ (4085112751562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19963059300104945079 rfl
  have hInt4 : (4085112751562500000 : Int) * 1099511627776 < ((89921058347 : Int)+1) * 49950801888541918043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29987742588436972963 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P07AtanRatio) = N3.frac (89921058347) 1099511627776 := root129_rdn_cert (89921058347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89921058347 : Int) * 1099511627776 = (89921058347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P07AtanRatio) = q11EdgeS001G019082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P07AtanUp_exact : rup q11EdgeS001G019082P07AtanRatio = q11EdgeS001G019082P07AtanUp := by
  have hBridge1 : q11EdgeS001G019082P07AtanRatio = N3.frac (4085112751562500000) (49950801888541918043) := rfl
  have hInt2 : 0 < (49950801888541918043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89921058348 : Int)-1) * 49950801888541918043 < (4085112751562500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19963059300104945078 rfl
  have hInt4 : (4085112751562500000 : Int) * 1099511627776 ≤ (89921058348 : Int) * 49950801888541918043 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29987742588436972964 rfl
  have hBridge5 : (rup q11EdgeS001G019082P07AtanRatio) = N3.frac (89921058348) 1099511627776 := root129_rup_cert (89921058348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P07AtanUp = N3.frac (22480264587) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89921058348 : Int) * 274877906944 = (22480264587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P07AtanRatio) = q11EdgeS001G019082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P07AtanH0 : Rat := ((8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G019082P07AtanH1 : Rat := ((2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G019082P07AtanH2 : Rat := ((1218605664094440167628867764833333641381795678445631122283963383288302801613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G019082P07AtanH3 : Rat := ((143940096152413360930540603580797474794133563996559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G019082P07AtanH4 : Rat := ((13225411845152719716416255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P07AtanP1 : Rat := ((8085796734244578372409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082P07AtanP2 : Rat := ((65380108827520288765723274404662235492463281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082P07AtanP3 : Rat := ((528650270442118680825580348862749984079680857122858395853176013929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082P07AtanP4 : Rat := ((4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082P07AtanP5 : Rat := ((34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082P07AtanP6 : Rat := ((279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082P07AtanH6_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 6 0 = q11EdgeS001G019082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P07AtanH5_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 5 1 = q11EdgeS001G019082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8085796734244578372409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH6)) = q11EdgeS001G019082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P07AtanDown ^ 2) 5 0 q11EdgeS001G019082P07AtanH6 q11EdgeS001G019082P07AtanH5 q11EdgeS001G019082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d937fcf8c08f2e9 : q11EdgeS001G019082P07AtanH4 = N3.frac (13225411845152719716416255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanH4_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 4 2 = q11EdgeS001G019082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH4 = N3.frac (13225411845152719716416255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d937fcf8c08f2e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8085796734244578372409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8085796734244578372409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH5) = N3.frac (-8085796734244578372409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8085796734244578372409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13225411845152719716416255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH5)) = N3.frac (13225411845152719716416255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13225411845152719716416255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13225411845152719716416255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH5)) = q11EdgeS001G019082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P07AtanDown ^ 2) 4 1 q11EdgeS001G019082P07AtanH5 q11EdgeS001G019082P07AtanH4 q11EdgeS001G019082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c68e03a30ed2b13 : q11EdgeS001G019082P07AtanH3 = N3.frac (143940096152413360930540603580797474794133563996559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanH3_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 3 3 = q11EdgeS001G019082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH3 = N3.frac (143940096152413360930540603580797474794133563996559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c68e03a30ed2b13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P07AtanH4 = N3.frac (13225411845152719716416255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d937fcf8c08f2e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8085796734244578372409 : Int) * (13225411845152719716416255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-106937991906575424517742122587792021686251108295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH4) = N3.frac (-106937991906575424517742122587792021686251108295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-106937991906575424517742122587792021686251108295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143940096152413360930540603580797474794133563996559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH4)) = N3.frac (143940096152413360930540603580797474794133563996559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143940096152413360930540603580797474794133563996559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143940096152413360930540603580797474794133563996559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH4)) = q11EdgeS001G019082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P07AtanDown ^ 2) 3 2 q11EdgeS001G019082P07AtanH4 q11EdgeS001G019082P07AtanH3 q11EdgeS001G019082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb698b257789f44c : q11EdgeS001G019082P07AtanH2 = N3.frac (1218605664094440167628867764833333641381795678445631122283963383288302801613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanH2_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 2 4 = q11EdgeS001G019082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH2 = N3.frac (1218605664094440167628867764833333641381795678445631122283963383288302801613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb698b257789f44c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P07AtanH3 = N3.frac (143940096152413360930540603580797474794133563996559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c68e03a30ed2b13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8085796734244578372409 : Int) * (143940096152413360930540603580797474794133563996559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1163870359396034554471480636301778017330132417834563138861942841496540631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH3) = N3.frac (-1163870359396034554471480636301778017330132417834563138861942841496540631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1163870359396034554471480636301778017330132417834563138861942841496540631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218605664094440167628867764833333641381795678445631122283963383288302801613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH3)) = N3.frac (1218605664094440167628867764833333641381795678445631122283963383288302801613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218605664094440167628867764833333641381795678445631122283963383288302801613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218605664094440167628867764833333641381795678445631122283963383288302801613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH3)) = q11EdgeS001G019082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P07AtanDown ^ 2) 2 3 q11EdgeS001G019082P07AtanH3 q11EdgeS001G019082P07AtanH2 q11EdgeS001G019082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2fe2ac3e296adfbc : q11EdgeS001G019082P07AtanH1 = N3.frac (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanH1_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 1 5 = q11EdgeS001G019082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH1 = N3.frac (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fe2ac3e296adfbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P07AtanH2 = N3.frac (1218605664094440167628867764833333641381795678445631122283963383288302801613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb698b257789f44c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8085796734244578372409 : Int) * (1218605664094440167628867764833333641381795678445631122283963383288302801613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9853397699066769964904518244071950818503673252989823201928448128053156788691851461568462359895717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH2) = N3.frac (-9853397699066769964904518244071950818503673252989823201928448128053156788691851461568462359895717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9853397699066769964904518244071950818503673252989823201928448128053156788691851461568462359895717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH2)) = N3.frac (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH2)) = q11EdgeS001G019082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P07AtanDown ^ 2) 1 4 q11EdgeS001G019082P07AtanH2 q11EdgeS001G019082P07AtanH1 q11EdgeS001G019082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1640f062f16719f8 : q11EdgeS001G019082P07AtanH0 = N3.frac (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanH0_exact : hsum (-q11EdgeS001G019082P07AtanDown ^ 2) 0 6 = q11EdgeS001G019082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge8 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (-8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P07AtanH0 = N3.frac (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1640f062f16719f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P07AtanH1 = N3.frac (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fe2ac3e296adfbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8085796734244578372409 : Int) * (2457211628789584375201345552381760741547620050068944126086904608906610626487947983814952748051849563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19868513763414622535054294893072189202043486401905754705155374929462115522001163209999955932297684276920490453660657907267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH1) = N3.frac (-19868513763414622535054294893072189202043486401905754705155374929462115522001163209999955932297684276920490453660657907267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19868513763414622535054294893072189202043486401905754705155374929462115522001163209999955932297684276920490453660657907267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH1)) = N3.frac (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P07AtanDown ^ 2)) * q11EdgeS001G019082P07AtanH1)) = q11EdgeS001G019082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P07AtanDown ^ 2) 0 5 q11EdgeS001G019082P07AtanH1 q11EdgeS001G019082P07AtanH0 q11EdgeS001G019082P07AtanH1_exact hBridge33
theorem q11EdgeS001G019082P07AtanP0_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1626742856b2879c : q11EdgeS001G019082P07AtanP1 = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanP1_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP1 = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1626742856b2879c
  have hBridge2 : q11EdgeS001G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge10 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8085796734244578372409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07AtanP0 * (q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8085796734244578372409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8085796734244578372409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P07AtanP0 * (q11EdgeS001G019082P07AtanDown ^ 2)) = q11EdgeS001G019082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07AtanDown ^ 2) 0 q11EdgeS001G019082P07AtanP0 q11EdgeS001G019082P07AtanP1 q11EdgeS001G019082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f969525be3cdea6 : q11EdgeS001G019082P07AtanP2 = N3.frac (65380108827520288765723274404662235492463281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanP2_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP2 = N3.frac (65380108827520288765723274404662235492463281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f969525be3cdea6
  have hBridge2 : q11EdgeS001G019082P07AtanP1 = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1626742856b2879c
  have hBridge3 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge10 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8085796734244578372409 : Int) * (8085796734244578372409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (65380108827520288765723274404662235492463281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07AtanP1 * (q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (65380108827520288765723274404662235492463281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65380108827520288765723274404662235492463281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (65380108827520288765723274404662235492463281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P07AtanP1 * (q11EdgeS001G019082P07AtanDown ^ 2)) = q11EdgeS001G019082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07AtanDown ^ 2) 1 q11EdgeS001G019082P07AtanP1 q11EdgeS001G019082P07AtanP2 q11EdgeS001G019082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5855e9daf3a0508e : q11EdgeS001G019082P07AtanP3 = N3.frac (528650270442118680825580348862749984079680857122858395853176013929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanP3_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP3 = N3.frac (528650270442118680825580348862749984079680857122858395853176013929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5855e9daf3a0508e
  have hBridge2 : q11EdgeS001G019082P07AtanP2 = N3.frac (65380108827520288765723274404662235492463281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f969525be3cdea6
  have hBridge3 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge10 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65380108827520288765723274404662235492463281 : Int) * (8085796734244578372409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (528650270442118680825580348862749984079680857122858395853176013929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07AtanP2 * (q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (528650270442118680825580348862749984079680857122858395853176013929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528650270442118680825580348862749984079680857122858395853176013929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (528650270442118680825580348862749984079680857122858395853176013929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P07AtanP2 * (q11EdgeS001G019082P07AtanDown ^ 2)) = q11EdgeS001G019082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07AtanDown ^ 2) 2 q11EdgeS001G019082P07AtanP2 q11EdgeS001G019082P07AtanP3 q11EdgeS001G019082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e3b7a07252a48f3 : q11EdgeS001G019082P07AtanP4 = N3.frac (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanP4_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP4 = N3.frac (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e3b7a07252a48f3
  have hBridge2 : q11EdgeS001G019082P07AtanP3 = N3.frac (528650270442118680825580348862749984079680857122858395853176013929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5855e9daf3a0508e
  have hBridge3 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge10 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528650270442118680825580348862749984079680857122858395853176013929 : Int) * (8085796734244578372409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07AtanP3 * (q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P07AtanP3 * (q11EdgeS001G019082P07AtanDown ^ 2)) = q11EdgeS001G019082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07AtanDown ^ 2) 3 q11EdgeS001G019082P07AtanP3 q11EdgeS001G019082P07AtanP4 q11EdgeS001G019082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a9b62f2fdb6dac1 : q11EdgeS001G019082P07AtanP5 = N3.frac (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanP5_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP5 = N3.frac (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a9b62f2fdb6dac1
  have hBridge2 : q11EdgeS001G019082P07AtanP4 = N3.frac (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e3b7a07252a48f3
  have hBridge3 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge10 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4274558630298396388178177076286939033667741275520428059737352537961797132306153133284961 : Int) * (8085796734244578372409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07AtanP4 * (q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P07AtanP4 * (q11EdgeS001G019082P07AtanDown ^ 2)) = q11EdgeS001G019082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07AtanDown ^ 2) 4 q11EdgeS001G019082P07AtanP4 q11EdgeS001G019082P07AtanP5 q11EdgeS001G019082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4695596b56d9ec7a : q11EdgeS001G019082P07AtanP6 = N3.frac (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanP6_exact : (q11EdgeS001G019082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P07AtanP6 = N3.frac (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4695596b56d9ec7a
  have hBridge2 : q11EdgeS001G019082P07AtanP5 = N3.frac (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a9b62f2fdb6dac1
  have hBridge3 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89921058347 : Int) * (89921058347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8085796734244578372409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P07AtanDown ^ 2) = (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanDown) := pow_two q11EdgeS001G019082P07AtanDown
  have hBridge10 : (q11EdgeS001G019082P07AtanDown ^ 2) = N3.frac (8085796734244578372409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34563212213203751553533726556137943203298592224679138770560337978539645776929000622059486911152125404977041049 : Int) * (8085796734244578372409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P07AtanP5 * (q11EdgeS001G019082P07AtanDown ^ 2)) = N3.frac (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P07AtanP5 * (q11EdgeS001G019082P07AtanDown ^ 2)) = q11EdgeS001G019082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P07AtanDown ^ 2) 5 q11EdgeS001G019082P07AtanP5 q11EdgeS001G019082P07AtanP6 q11EdgeS001G019082P07AtanP5_exact hBridge19
def q11EdgeS001G019082P07AtanSeries : QI := ⟨((12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Rat) / (45045 * 2 ^ 520)), ((12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G019082P07AtanShifted : QI := ⟨((12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Rat) / (45045 * 2 ^ 520)), ((12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G019082P07AtanPositive : QI := ⟨((4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G019082P07AtanValue : QI := ⟨((1637387443563 : Rat) / 1099511627776), ((1637387443565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_82f2e35d2ce1ec2d : q11EdgeS001G019082P07AtanSeries.lo = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b6911879c1d7020 : q11EdgeS001G019082P07AtanSeries.hi = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanSeries_exact : atser q11EdgeS001G019082P07AtanRatio = q11EdgeS001G019082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P07AtanRatio q11EdgeS001G019082P07AtanDown q11EdgeS001G019082P07AtanUp q11EdgeS001G019082P07AtanH0 q11EdgeS001G019082P07AtanP6 q11EdgeS001G019082P07AtanSeries
    q11EdgeS001G019082P07AtanDown_exact q11EdgeS001G019082P07AtanUp_exact q11EdgeS001G019082P07AtanH0_exact q11EdgeS001G019082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07AtanDown = N3.frac (89921058347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P07AtanUp = N3.frac (22480264587) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G019082P07AtanH0 = N3.frac (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1640f062f16719f8
  have hBridge7 : q11EdgeS001G019082P07AtanP6 = N3.frac (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4695596b56d9ec7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89921058347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89921058347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (89921058347 : Int) * (8927627313807723640622705636097363955350387085751353717253079295483881894766353576181721193183379901648484000431909406640573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (802781696585175196227685572916516813601956859966882769943349483894623797457342193856268660887129162806800451286933698955145113990512831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanH0) = N3.frac (802781696585175196227685572916516813601956859966882769943349483894623797457342193856268660887129162806800451286933698955145113990512831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89921058347 : Int) * (279471108438525220176442676600925332880297933954660027955282562379571526660329581514533252874403861627029011481538478653777202017041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) = N3.frac (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) / (13 : Rat)) = N3.frac (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((802781696585175196227685572916516813601956859966882769943349483894623797457342193856268660887129162806800451286933698955145113990512831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanH0) - ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) / (13 : Rat))) = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((802781696585175196227685572916516813601956859966882769943349483894623797457342193856268660887129162806800451286933698955145113990512831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25130337848201390386116923557532658492119668085880536826315614398605118409683362349618437260190975104206190093693154452351913794512749849291227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12616545766706208303612980655397042619584143964992691577384004288785185427448907053796944261061628711123275899862372998763717266617329022509337558905075572376883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanH0) + ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) / (13 : Rat))) = N3.frac (12616545766706208303612980655397042619584143964992691577384004288785185427448907053796944261061628711123275899862372998763717266617329022509337558905075572376883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22480264587 : Int) * 1099511627776 - (89921058347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082P07AtanUp - q11EdgeS001G019082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12616545766706208303612980655397042619584143964992691577384004288785185427448907053796944261061628711123275899862372998763717266617329022509337558905075572376883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanH0) + ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P07AtanUp - q11EdgeS001G019082P07AtanDown)) = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P07AtanSeries.lo = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82f2e35d2ce1ec2d
  have hBridge52 : q11EdgeS001G019082P07AtanSeries.hi = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6911879c1d7020
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanH0) - ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) / (13 : Rat))) = q11EdgeS001G019082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanH0) + ((q11EdgeS001G019082P07AtanDown * q11EdgeS001G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P07AtanUp - q11EdgeS001G019082P07AtanDown)) = q11EdgeS001G019082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69c166fcd85abbb3 : q11EdgeS001G019082P07AtanShifted.lo = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5295aca6f5792569 : q11EdgeS001G019082P07AtanShifted.hi = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanShifted_exact : atanS q11EdgeS001G019082P07AtanReduced = q11EdgeS001G019082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P07AtanReduced q11EdgeS001G019082P07AtanRatio q11EdgeS001G019082P07AtanIndex q11EdgeS001G019082P07AtanSeries q11EdgeS001G019082P07AtanShifted
    q11EdgeS001G019082P07AtanIndex_exact q11EdgeS001G019082P07AtanRatio_exact q11EdgeS001G019082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07AtanSeries.lo = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82f2e35d2ce1ec2d
  have hBridge5 : q11EdgeS001G019082P07AtanSeries.hi = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6911879c1d7020
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P07AtanSeries.lo) = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P07AtanSeries.hi) = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P07AtanShifted.lo = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c166fcd85abbb3
  have hBridge17 : q11EdgeS001G019082P07AtanShifted.hi = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5295aca6f5792569
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P07AtanSeries.lo) = q11EdgeS001G019082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P07AtanSeries.hi) = q11EdgeS001G019082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_37186c9b8e901b36 : q11EdgeS001G019082P07AtanPositive.lo = N3.frac (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_809a6de51084c223 : q11EdgeS001G019082P07AtanPositive.hi = N3.frac (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P07AtanPositive_exact : atanP q11EdgeS001G019082P07AtanMagnitude = q11EdgeS001G019082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P07AtanMagnitude q11EdgeS001G019082P07AtanReduced q11EdgeS001G019082P07AtanShifted q11EdgeS001G019082P07AtanPositive
    q11EdgeS001G019082P07AtanReduced_exact q11EdgeS001G019082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07AtanMagnitude = N3.frac (49950801888541918043) (4085112751562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4085112751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4085112751562499999 rfl
  have hInt7 : (1 : Int) * 4085112751562500000 < (49950801888541918043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45865689136979418042 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P07AtanShifted.lo = N3.frac (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69c166fcd85abbb3
  have hBridge24 : q11EdgeS001G019082P07AtanShifted.hi = N3.frac (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5295aca6f5792569
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12616545766846827467061964525459626666800177141235137180720347914275636152695231923772080603419947899535770895703267402876081027945654476573811099716697413354803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P07AtanShifted.hi) = N3.frac (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12616545766706034150371692619761666829303890263669341188084169136664979060241124720326365155360545855353062776404900849866367973056974223746741585548619984173773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P07AtanShifted.lo) = N3.frac (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P07AtanPositive.lo = N3.frac (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37186c9b8e901b36
  have hBridge46 : q11EdgeS001G019082P07AtanPositive.hi = N3.frac (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_809a6de51084c223
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P07AtanShifted.hi) = q11EdgeS001G019082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P07AtanShifted.lo) = q11EdgeS001G019082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P07AtanValue_exact : atanI q11EdgeS001G019082P07AtanArgument = q11EdgeS001G019082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P07AtanArgument q11EdgeS001G019082P07AtanMagnitude q11EdgeS001G019082P07AtanPositive q11EdgeS001G019082P07AtanValue
    q11EdgeS001G019082P07AtanMagnitude_exact q11EdgeS001G019082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07AtanArgument = N3.frac (49950801888541918043) (4085112751562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4085112751562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4085112751562499999 rfl
  have hInt7 : (0 : Int) * 4085112751562500000 ≤ (49950801888541918043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49950801888541918043 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P07AtanPositive.lo = N3.frac (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37186c9b8e901b36
  have hBridge10 : q11EdgeS001G019082P07AtanPositive.hi = N3.frac (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_809a6de51084c223
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637387443563 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1588883086633422919661869565616524755884959667781095459511988930827765219276176405131623477789529909157110435954614391304191657450080611622228731483399010240112748749737951232 rfl
  have hInt13 : (4391633082499983078410556621434521748675006719241708775385228052052593725165720849553778367972061593917640027985992062766397935301845282366984965292850189654296597136126468057 : Int) * 1099511627776 < ((1637387443563 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1360114512020211291033013032255459320347013151499101609333508262690041717904794901362714548386877146020123377775904476668012168972107538979514939021869828159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P07AtanPositive.lo) = N3.frac (1637387443563) 1099511627776 := root129_rdn_cert (1637387443563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637387443565 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1592535361028445534765728144090727424558833050613214884416725943894999362765113437631770298713364848451937848823808041749999424461830626344183486955995522745878453218101428223 rfl
  have hInt17 : (4391633082502668497826284883996308745974671906720772751412066985240994853417169313370292334147136563902693278619848923958759649393246447202967763183354941236106089109258280999 : Int) * 1099511627776 ≤ (1637387443565 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1356462237625188675929154453781256651673139768666982184428771249622807574415857868862567727463042206725295964906710826222204401960357524257560183549273315654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G019082P07AtanPositive.hi) = N3.frac (1637387443565) 1099511627776 := root129_rup_cert (1637387443565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P07AtanValue.lo = N3.frac (1637387443563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082P07AtanValue.hi = N3.frac (1637387443565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637387443563 : Int) * 1099511627776 = (1637387443563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P07AtanPositive.lo) = q11EdgeS001G019082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637387443565 : Int) * 1099511627776 = (1637387443565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P07AtanPositive.hi) = q11EdgeS001G019082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P07 : EV := ⟨⟨((-442725752585 : Rat) / 549755813888), ((-885451505167 : Rat) / 1099511627776)⟩, ⟨((543434376437 : Rat) / 2199023255552), ((67929297055 : Rat) / 274877906944)⟩, ⟨((1637387443563 : Rat) / 1099511627776), ((1637387443565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082P07AtU_exact : edge q11EdgeS001G019082P07U q11EdgeS001G019082Y = q11EdgeS001G019082P07 := by
  refine q11Edge082_exact q11EdgeS001G019082P07U q11EdgeS001G019082Y q11EdgeS001G019082P07LogArgument q11EdgeS001G019082P07AtanArgument q11EdgeS001G019082P07LogValue q11EdgeS001G019082P07AtanValue q11EdgeS001G019082P07
    q11EdgeS001G019082P07LogArgument_exact q11EdgeS001G019082P07AtanArgument_exact q11EdgeS001G019082P07LogValue_exact q11EdgeS001G019082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P07U = N3.frac (49950801888541918043) (39143966131946425625) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (39143966131946425625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39143966131946425624 rfl
  have hInt18 : (0 : Int) * 39143966131946425625 ≤ (49950801888541918043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49950801888541918043 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P07LogValue.lo = N3.frac (543434376437) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G019082P07LogValue.hi = N3.frac (67929297055) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543434376437 : Int) * (2199023255552 : Int) = (543434376437 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) = N3.frac (543434376437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67929297055 : Int) * (274877906944 : Int) = (67929297055 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) = N3.frac (67929297055) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P07AtanValue.lo = N3.frac (1637387443563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082P07AtanValue.hi = N3.frac (1637387443565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543434376437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655588879115 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655588879115) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17215698367738011533667467264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49950801888541918043 : Int) * (-1655588879115 : Int) * (17215698367738011533667467264000 : Int) = (-16539598421909307850900512874389 : Int) * 39143966131946425625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) - (1 : Rat))) = N3.frac (-16539598421909307850900512874389) (17215698367738011533667467264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1637387443563 : Int) * (2151962295967251441708433408 : Int) = (334445616247376730440859375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.lo) = N3.frac (334445616247376730440859375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17215698367738011533667467264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17215698367738011533667467264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16539598421909307850900512874389 : Int) * 2151962295967251441708433408 + (334445616247376730440859375 : Int) * 17215698367738011533667467264000) * (17215698367738011533667467264000 : Int) = (-13864033491930294007373637874389 : Int) * 17215698367738011533667467264000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.lo)) = N3.frac (-13864033491930294007373637874389) (17215698367738011533667467264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67929297055 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-206948609889 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) - (1 : Rat)) = N3.frac (-206948609889) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39143966131946425625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10759811479836257208542167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49950801888541918043 : Int) * (-206948609889 : Int) * (10759811479836257208542167040000 : Int) = (-10337249013674585856104617327227 : Int) * 39143966131946425625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) - (1 : Rat))) = N3.frac (-10337249013674585856104617327227) (10759811479836257208542167040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1637387443565 : Int) * (2151962295967251441708433408 : Int) = (334445616247785241716015625 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.hi) = N3.frac (334445616247785241716015625) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10759811479836257208542167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10759811479836257208542167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10337249013674585856104617327227 : Int) * 2151962295967251441708433408 + (334445616247785241716015625 : Int) * 10759811479836257208542167040000) * (10759811479836257208542167040000 : Int) = (-8665020932435659647524539202227 : Int) * 10759811479836257208542167040000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.hi)) = N3.frac (-8665020932435659647524539202227) (10759811479836257208542167040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17215698367738011533667467264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-885451505170 : Int) * 17215698367738011533667467264000 ≤ (-13864033491930294007373637874389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13075556335032293270287743451136 rfl
  have hInt80 : (-13864033491930294007373637874389 : Int) * 1099511627776 < ((-885451505170 : Int)+1) * 17215698367738011533667467264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4140142032705718263379723812863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.lo))) = N3.frac (-885451505170) 1099511627776 := root129_rdn_cert (-885451505170 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10759811479836257208542167040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-885451505167 : Int)-1) * 10759811479836257208542167040000 < (-8665020932435659647524539202227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9493972045227365419546048462847 rfl
  have hInt84 : (-8665020932435659647524539202227 : Int) * 1099511627776 ≤ (-885451505167 : Int) * 10759811479836257208542167040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265839434608891788996118577152 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.hi))) = N3.frac (-885451505167) 1099511627776 := root129_rup_cert (-885451505167 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P07.g.lo = N3.frac (-442725752585) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-885451505170 : Int) * 549755813888 = (-442725752585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.lo))) = q11EdgeS001G019082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P07.g.hi = N3.frac (-885451505167) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-885451505167 : Int) * 1099511627776 = (-885451505167 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P07AtanValue.hi))) = q11EdgeS001G019082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P07.l.lo = N3.frac (543434376437) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543434376437 : Int) * 2199023255552 = (543434376437 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.lo) = q11EdgeS001G019082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P07.l.hi = N3.frac (67929297055) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67929297055 : Int) * 274877906944 = (67929297055 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P07LogValue.hi) = q11EdgeS001G019082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P07.a.lo = N3.frac (1637387443563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637387443563 : Int) * 1099511627776 = (1637387443563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082P07AtanValue.lo = q11EdgeS001G019082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P07.a.hi = N3.frac (1637387443565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637387443565 : Int) * 1099511627776 = (1637387443565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082P07AtanValue.hi = q11EdgeS001G019082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P07_exact : edge (q11EdgeS001G019082X - pinnedEdge 7) q11EdgeS001G019082Y = q11EdgeS001G019082P07 := by
  rw [q11EdgeS001G019082P07U_exact]
  exact q11EdgeS001G019082P07AtU_exact

end Li2Lean.P0.Q11Data
end
