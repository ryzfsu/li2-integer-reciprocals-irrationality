/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082E0U : Rat := ((3006277559711999408441 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082E0LogArgument : Rat := ((9112876612851368774222475108658333942050481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082E0AtanArgument : Rat := ((3006277559711999408441 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082E0U_exact : q11EdgeS003G004082X = q11EdgeS003G004082E0U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082E0U = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006277559711999408441 : Int) * 1261467645059924045000 = (3006277559711999408441 : Int) * 1261467645059924045000 := rfl
  have hBridge6 : q11EdgeS003G004082X = q11EdgeS003G004082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G004082E0LogArgument_exact : q11EdgeS003G004082E0U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082E0LogArgument := by
  have hBridge1 : q11EdgeS003G004082E0U = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006277559711999408441 : Int) * (3006277559711999408441 : Int) * (1591300619533030512853638941169162025000000 : Int) = (9037704766027934168741850108658333942050481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082E0U * q11EdgeS003G004082E0U) = N3.frac (9037704766027934168741850108658333942050481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0U ^ 2) = (q11EdgeS003G004082E0U * q11EdgeS003G004082E0U) := pow_two q11EdgeS003G004082E0U
  have hBridge8 : (q11EdgeS003G004082E0U ^ 2) = N3.frac (9037704766027934168741850108658333942050481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9037704766027934168741850108658333942050481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (9112876612851368774222475108658333942050481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082E0U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (9112876612851368774222475108658333942050481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082E0LogArgument = N3.frac (9112876612851368774222475108658333942050481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9112876612851368774222475108658333942050481 : Int) * 1591300619533030512853638941169162025000000 = (9112876612851368774222475108658333942050481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082E0U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082E0AtanArgument_exact : q11EdgeS003G004082E0U / q11EdgeS003G004082Y = q11EdgeS003G004082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G004082E0U = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3006277559711999408441 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (3006277559711999408441 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082E0U / q11EdgeS003G004082Y) = N3.frac (3006277559711999408441) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082E0AtanArgument = N3.frac (3006277559711999408441) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3006277559711999408441 : Int) * 274174847175000000000 = (3006277559711999408441 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082E0U / q11EdgeS003G004082Y) = q11EdgeS003G004082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082E0LogK : Int := 3
def q11EdgeS003G004082E0LogDown : Rat := ((787069526283 : Rat) / 1099511627776)
def q11EdgeS003G004082E0LogUp : Rat := ((196767381571 : Rat) / 274877906944)
def q11EdgeS003G004082E0LogY : Rat := ((-312442101493 : Rat) / 1886581154059)
theorem q11EdgeS003G004082E0LogK_exact : logRed q11EdgeS003G004082E0LogArgument = q11EdgeS003G004082E0LogK := by
  have hBridge1 : q11EdgeS003G004082E0LogArgument = N3.frac (9112876612851368774222475108658333942050481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (208490863981091900453497520739194786947921 : Int) * 9112876612851368774222475108658333942050481 + (-1193961401789695616806685620136651914508580 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082E0LogArgument.num = (9112876612851368774222475108658333942050481 : Int) ∧ q11EdgeS003G004082E0LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (208490863981091900453497520739194786947921) (-1193961401789695616806685620136651914508580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9112876612851368774222475108658333942050481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9112876612851368774222475108658333942050481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9112876612851368774222475108658333942050481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9112876612851368774222475108658333942050481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (9112876612851368774222475108658333942050481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082E0LogArgument / pow2z (2 : Int)) = N3.frac (9112876612851368774222475108658333942050481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6365202478132122051414555764676648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6365202478132122051414555764676648099999999 rfl
  have hInt41 : (4 : Int) * 6365202478132122051414555764676648100000000 < (9112876612851368774222475108658333942050481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877819926025618117009202267268409426151442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G004082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9112876612851368774222475108658333942050481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G004082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G004082E0LogDown_exact : rdn (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK) = q11EdgeS003G004082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogArgument = N3.frac (9112876612851368774222475108658333942050481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12730404956264244102829111529353296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9112876612851368774222475108658333942050481 : Int) * 1 * (12730404956264244102829111529353296200000000 : Int) = (9112876612851368774222475108658333942050481 : Int) * 1591300619533030512853638941169162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK) = N3.frac (9112876612851368774222475108658333942050481) (12730404956264244102829111529353296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12730404956264244102829111529353296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (787069526283 : Int) * 12730404956264244102829111529353296200000000 ≤ (9112876612851368774222475108658333942050481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395902310226283974694734573531194873760256 rfl
  have hInt18 : (9112876612851368774222475108658333942050481 : Int) * 1099511627776 < ((787069526283 : Int)+1) * 12730404956264244102829111529353296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12334502646037960128134376955822101326239743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK)) = N3.frac (787069526283) 1099511627776 := root129_rdn_cert (787069526283 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082E0LogDown = N3.frac (787069526283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787069526283 : Int) * 1099511627776 = (787069526283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK)) = q11EdgeS003G004082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082E0LogUp_exact : rup (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK) = q11EdgeS003G004082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogArgument = N3.frac (9112876612851368774222475108658333942050481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12730404956264244102829111529353296200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9112876612851368774222475108658333942050481 : Int) * 1 * (12730404956264244102829111529353296200000000 : Int) = (9112876612851368774222475108658333942050481 : Int) * 1591300619533030512853638941169162025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK) = N3.frac (9112876612851368774222475108658333942050481) (12730404956264244102829111529353296200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12730404956264244102829111529353296200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((787069526284 : Int)-1) * 12730404956264244102829111529353296200000000 < (9112876612851368774222475108658333942050481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395902310226283974694734573531194873760255 rfl
  have hInt18 : (9112876612851368774222475108658333942050481 : Int) * 1099511627776 ≤ (787069526284 : Int) * 12730404956264244102829111529353296200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12334502646037960128134376955822101326239744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK)) = N3.frac (787069526284) 1099511627776 := root129_rup_cert (787069526284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082E0LogUp = N3.frac (196767381571) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (787069526284 : Int) * 274877906944 = (196767381571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082E0LogArgument / pow2z q11EdgeS003G004082E0LogK)) = q11EdgeS003G004082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082E0LogY_exact : logCoordinate q11EdgeS003G004082E0LogDown = q11EdgeS003G004082E0LogY := by
  have hBridge1 : q11EdgeS003G004082E0LogDown = N3.frac (787069526283) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((787069526283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-312442101493 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082E0LogDown - (1 : Rat)) = N3.frac (-312442101493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((787069526283 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1886581154059 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082E0LogDown + (1 : Rat)) = N3.frac (1886581154059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-312442101493 : Int) * 1099511627776 * (1886581154059 : Int) = (-312442101493 : Int) * 1099511627776 * (1886581154059 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082E0LogDown - (1 : Rat)) / (q11EdgeS003G004082E0LogDown + (1 : Rat))) = N3.frac (-312442101493) (1886581154059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082E0LogDown = ((q11EdgeS003G004082E0LogDown - (1 : Rat)) / (q11EdgeS003G004082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082E0LogDown = N3.frac (-312442101493) (1886581154059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt23 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-312442101493 : Int) * 1886581154059 = (-312442101493 : Int) * 1886581154059 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082E0LogDown = q11EdgeS003G004082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082E0LogH0 : Rat := ((285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364 : Rat) / 282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495)
def q11EdgeS003G004082E0LogH1 : Rat := ((26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181 : Rat) / 79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895)
def q11EdgeS003G004082E0LogH2 : Rat := ((4552984576472001567661631498111459506524667420637922187763672886230813197984 : Rat) / 22318147806343262933907544945971685783667170010733729623475448863519970772295)
def q11EdgeS003G004082E0LogH3 : Rat := ((183066900373699691101117391567712672402890978673545 : Rat) / 1254114420438152844564433618817915241784602060554739)
def q11EdgeS003G004082E0LogH4 : Rat := ((40029653560424730229391732 : Rat) / 352359656634208240925372619)
def q11EdgeS003G004082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082E0LogP1 : Rat := ((97620066785362112829049 : Rat) / 3559188450850588292175481)
def q11EdgeS003G004082E0LogP2 : Rat := ((9529677439178559193336068461775891870298244401 : Rat) / 12667822428668210551155895139574901432167697581361)
def q11EdgeS003G004082E0LogP3 : Rat := ((930287748055569542450968107888057415180357990217651137840424134404649 : Rat) / 45087167285541945321025343325195324815489232344916625501970603764686809641)
def q11EdgeS003G004082E0LogP4 : Rat := ((90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801 : Rat) / 160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321)
def q11EdgeS003G004082E0LogP5 : Rat := ((8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249 : Rat) / 571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401)
def q11EdgeS003G004082E0LogP6 : Rat := ((865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201 : Rat) / 2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881)
theorem q11EdgeS003G004082E0LogH6_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 6 0 = q11EdgeS003G004082E0LogH6 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082E0LogH5_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 5 1 = q11EdgeS003G004082E0LogH5 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97620066785362112829049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3559188450850588292175481 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH6)) = q11EdgeS003G004082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 5 0 q11EdgeS003G004082E0LogH6 q11EdgeS003G004082E0LogH5 q11EdgeS003G004082E0LogH6_exact hBridge32
theorem q11EdgeS003G004082E0LogH4_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 4 2 = q11EdgeS003G004082E0LogH4 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH4 = N3.frac (40029653560424730229391732) (352359656634208240925372619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39151072959356471213930291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97620066785362112829049 : Int) * (1 : Int) * (39151072959356471213930291 : Int) = (97620066785362112829049 : Int) * 3559188450850588292175481 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH5) = N3.frac (97620066785362112829049) (39151072959356471213930291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39151072959356471213930291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352359656634208240925372619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39151072959356471213930291 + (97620066785362112829049 : Int) * 9) * (352359656634208240925372619 : Int) = (40029653560424730229391732 : Int) * 9 * 39151072959356471213930291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH5)) = N3.frac (40029653560424730229391732) (352359656634208240925372619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352359656634208240925372619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352359656634208240925372619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40029653560424730229391732 : Int) * 352359656634208240925372619 = (40029653560424730229391732 : Int) * 352359656634208240925372619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH5)) = q11EdgeS003G004082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 4 1 q11EdgeS003G004082E0LogH5 q11EdgeS003G004082E0LogH4 q11EdgeS003G004082E0LogH5_exact hBridge32
theorem q11EdgeS003G004082E0LogH3_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 3 3 = q11EdgeS003G004082E0LogH3 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH3 = N3.frac (183066900373699691101117391567712672402890978673545) (1254114420438152844564433618817915241784602060554739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E0LogH4 = N3.frac (40029653560424730229391732) (352359656634208240925372619) := rfl
  have hInt19 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352359656634208240925372619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1254114420438152844564433618817915241784602060554739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97620066785362112829049 : Int) * (40029653560424730229391732 : Int) * (1254114420438152844564433618817915241784602060554739 : Int) = (3907697453963570449055446022296209290804970022868 : Int) * 3559188450850588292175481 * 352359656634208240925372619 := rfl
  have hBridge23 : ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH4) = N3.frac (3907697453963570449055446022296209290804970022868) (1254114420438152844564433618817915241784602060554739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1254114420438152844564433618817915241784602060554739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1254114420438152844564433618817915241784602060554739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1254114420438152844564433618817915241784602060554739 + (3907697453963570449055446022296209290804970022868 : Int) * 7) * (1254114420438152844564433618817915241784602060554739 : Int) = (183066900373699691101117391567712672402890978673545 : Int) * 7 * 1254114420438152844564433618817915241784602060554739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH4)) = N3.frac (183066900373699691101117391567712672402890978673545) (1254114420438152844564433618817915241784602060554739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1254114420438152844564433618817915241784602060554739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1254114420438152844564433618817915241784602060554739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183066900373699691101117391567712672402890978673545 : Int) * 1254114420438152844564433618817915241784602060554739 = (183066900373699691101117391567712672402890978673545 : Int) * 1254114420438152844564433618817915241784602060554739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH4)) = q11EdgeS003G004082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 3 2 q11EdgeS003G004082E0LogH4 q11EdgeS003G004082E0LogH3 q11EdgeS003G004082E0LogH4_exact hBridge32
theorem q11EdgeS003G004082E0LogH2_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 2 4 = q11EdgeS003G004082E0LogH2 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH2 = N3.frac (4552984576472001567661631498111459506524667420637922187763672886230813197984) (22318147806343262933907544945971685783667170010733729623475448863519970772295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E0LogH3 = N3.frac (183066900373699691101117391567712672402890978673545) (1254114420438152844564433618817915241784602060554739) := rfl
  have hInt19 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1254114420438152844564433618817915241784602060554739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4463629561268652586781508989194337156733434002146745924695089772703994154459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97620066785362112829049 : Int) * (183066900373699691101117391567712672402890978673545 : Int) * (4463629561268652586781508989194337156733434002146745924695089772703994154459 : Int) = (17871003040669796176024501783424469958246683698235252613716622705363808705 : Int) * 3559188450850588292175481 * 1254114420438152844564433618817915241784602060554739 := rfl
  have hBridge23 : ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH3) = N3.frac (17871003040669796176024501783424469958246683698235252613716622705363808705) (4463629561268652586781508989194337156733434002146745924695089772703994154459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4463629561268652586781508989194337156733434002146745924695089772703994154459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22318147806343262933907544945971685783667170010733729623475448863519970772295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4463629561268652586781508989194337156733434002146745924695089772703994154459 + (17871003040669796176024501783424469958246683698235252613716622705363808705 : Int) * 5) * (22318147806343262933907544945971685783667170010733729623475448863519970772295 : Int) = (4552984576472001567661631498111459506524667420637922187763672886230813197984 : Int) * 5 * 4463629561268652586781508989194337156733434002146745924695089772703994154459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH3)) = N3.frac (4552984576472001567661631498111459506524667420637922187763672886230813197984) (22318147806343262933907544945971685783667170010733729623475448863519970772295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22318147806343262933907544945971685783667170010733729623475448863519970772295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22318147806343262933907544945971685783667170010733729623475448863519970772295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4552984576472001567661631498111459506524667420637922187763672886230813197984 : Int) * 22318147806343262933907544945971685783667170010733729623475448863519970772295 = (4552984576472001567661631498111459506524667420637922187763672886230813197984 : Int) * 22318147806343262933907544945971685783667170010733729623475448863519970772295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH3)) = q11EdgeS003G004082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 2 3 q11EdgeS003G004082E0LogH3 q11EdgeS003G004082E0LogH2 q11EdgeS003G004082E0LogH3_exact hBridge32
theorem q11EdgeS003G004082E0LogH1_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 1 5 = q11EdgeS003G004082E0LogH1 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH1 = N3.frac (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181) (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E0LogH2 = N3.frac (4552984576472001567661631498111459506524667420637922187763672886230813197984) (22318147806343262933907544945971685783667170010733729623475448863519970772295) := rfl
  have hInt19 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22318147806343262933907544945971685783667170010733729623475448863519970772295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97620066785362112829049 : Int) * (4552984576472001567661631498111459506524667420637922187763672886230813197984 : Int) * (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) = (444462658427920426843355902698905794774113245555221704066914096642449922271521562246957833183437216 : Int) * 3559188450850588292175481 * 22318147806343262933907544945971685783667170010733729623475448863519970772295 := rfl
  have hBridge23 : ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH2) = N3.frac (444462658427920426843355902698905794774113245555221704066914096642449922271521562246957833183437216) (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 + (444462658427920426843355902698905794774113245555221704066914096642449922271521562246957833183437216 : Int) * 3) * (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) = (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181 : Int) * 3 * 79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH2)) = N3.frac (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181) (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181 : Int) * 79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 = (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181 : Int) * 79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH2)) = q11EdgeS003G004082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 1 4 q11EdgeS003G004082E0LogH2 q11EdgeS003G004082E0LogH1 q11EdgeS003G004082E0LogH2_exact hBridge32
theorem q11EdgeS003G004082E0LogH0_exact : hsum (q11EdgeS003G004082E0LogY ^ 2) 0 6 = q11EdgeS003G004082E0LogH0 := by
  have hBridge1 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt2 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge6 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge8 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082E0LogH0 = N3.frac (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364) (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082E0LogH1 = N3.frac (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181) (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895) := rfl
  have hInt19 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97620066785362112829049 : Int) * (26922627297332364892441462909173088372330682756269909547468244050469535614905465656202182153594470181 : Int) * (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) = (2628188674802998541878193806438608820762297065535437597696377729762380038543611485098283551278087388268676351126524181087869 : Int) * 3559188450850588292175481 * 79434493916713333396794321019422547732669708532144063530203989861481257077901832281865672961233098895 := rfl
  have hBridge23 : ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH1) = N3.frac (2628188674802998541878193806438608820762297065535437597696377729762380038543611485098283551278087388268676351126524181087869) (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 + (2628188674802998541878193806438608820762297065535437597696377729762380038543611485098283551278087388268676351126524181087869 : Int) * 1) * (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) = (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364 : Int) * 1 * 282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH1)) = N3.frac (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364) (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364 : Int) * 282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 = (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364 : Int) * 282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082E0LogY ^ 2) * q11EdgeS003G004082E0LogH1)) = q11EdgeS003G004082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 0 5 q11EdgeS003G004082E0LogH1 q11EdgeS003G004082E0LogH0 q11EdgeS003G004082E0LogH1_exact hBridge32
theorem q11EdgeS003G004082E0LogP0_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082E0LogP0 := by
  have hBridge1 : q11EdgeS003G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082E0LogP1_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082E0LogP1 := by
  have hBridge1 : q11EdgeS003G004082E0LogP1 = N3.frac (97620066785362112829049) (3559188450850588292175481) := rfl
  have hBridge2 : q11EdgeS003G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt4 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge8 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge10 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97620066785362112829049 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1 * 3559188450850588292175481 := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogP0 * (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97620066785362112829049 : Int) * 3559188450850588292175481 = (97620066785362112829049 : Int) * 3559188450850588292175481 := rfl
  have hBridge19 : (q11EdgeS003G004082E0LogP0 * (q11EdgeS003G004082E0LogY ^ 2)) = q11EdgeS003G004082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 0 q11EdgeS003G004082E0LogP0 q11EdgeS003G004082E0LogP1 q11EdgeS003G004082E0LogP0_exact hBridge19
theorem q11EdgeS003G004082E0LogP2_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082E0LogP2 := by
  have hBridge1 : q11EdgeS003G004082E0LogP2 = N3.frac (9529677439178559193336068461775891870298244401) (12667822428668210551155895139574901432167697581361) := rfl
  have hBridge2 : q11EdgeS003G004082E0LogP1 = N3.frac (97620066785362112829049) (3559188450850588292175481) := rfl
  have hBridge3 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt4 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge8 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge10 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge9.trans hBridge8
  have hInt11 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12667822428668210551155895139574901432167697581361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97620066785362112829049 : Int) * (97620066785362112829049 : Int) * (12667822428668210551155895139574901432167697581361 : Int) = (9529677439178559193336068461775891870298244401 : Int) * 3559188450850588292175481 * 3559188450850588292175481 := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogP1 * (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (9529677439178559193336068461775891870298244401) (12667822428668210551155895139574901432167697581361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12667822428668210551155895139574901432167697581361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12667822428668210551155895139574901432167697581361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9529677439178559193336068461775891870298244401 : Int) * 12667822428668210551155895139574901432167697581361 = (9529677439178559193336068461775891870298244401 : Int) * 12667822428668210551155895139574901432167697581361 := rfl
  have hBridge19 : (q11EdgeS003G004082E0LogP1 * (q11EdgeS003G004082E0LogY ^ 2)) = q11EdgeS003G004082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 1 q11EdgeS003G004082E0LogP1 q11EdgeS003G004082E0LogP2 q11EdgeS003G004082E0LogP1_exact hBridge19
theorem q11EdgeS003G004082E0LogP3_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082E0LogP3 := by
  have hBridge1 : q11EdgeS003G004082E0LogP3 = N3.frac (930287748055569542450968107888057415180357990217651137840424134404649) (45087167285541945321025343325195324815489232344916625501970603764686809641) := rfl
  have hBridge2 : q11EdgeS003G004082E0LogP2 = N3.frac (9529677439178559193336068461775891870298244401) (12667822428668210551155895139574901432167697581361) := rfl
  have hBridge3 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt4 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge8 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge10 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge9.trans hBridge8
  have hInt11 : (12667822428668210551155895139574901432167697581361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45087167285541945321025343325195324815489232344916625501970603764686809641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9529677439178559193336068461775891870298244401 : Int) * (97620066785362112829049 : Int) * (45087167285541945321025343325195324815489232344916625501970603764686809641 : Int) = (930287748055569542450968107888057415180357990217651137840424134404649 : Int) * 12667822428668210551155895139574901432167697581361 * 3559188450850588292175481 := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogP2 * (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (930287748055569542450968107888057415180357990217651137840424134404649) (45087167285541945321025343325195324815489232344916625501970603764686809641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45087167285541945321025343325195324815489232344916625501970603764686809641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45087167285541945321025343325195324815489232344916625501970603764686809641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (930287748055569542450968107888057415180357990217651137840424134404649 : Int) * 45087167285541945321025343325195324815489232344916625501970603764686809641 = (930287748055569542450968107888057415180357990217651137840424134404649 : Int) * 45087167285541945321025343325195324815489232344916625501970603764686809641 := rfl
  have hBridge19 : (q11EdgeS003G004082E0LogP2 * (q11EdgeS003G004082E0LogY ^ 2)) = q11EdgeS003G004082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 2 q11EdgeS003G004082E0LogP2 q11EdgeS003G004082E0LogP3 q11EdgeS003G004082E0LogP2_exact hBridge19
theorem q11EdgeS003G004082E0LogP4_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082E0LogP4 := by
  have hBridge1 : q11EdgeS003G004082E0LogP4 = N3.frac (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801) (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321) := rfl
  have hBridge2 : q11EdgeS003G004082E0LogP3 = N3.frac (930287748055569542450968107888057415180357990217651137840424134404649) (45087167285541945321025343325195324815489232344916625501970603764686809641) := rfl
  have hBridge3 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt4 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge8 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge10 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge9.trans hBridge8
  have hInt11 : (45087167285541945321025343325195324815489232344916625501970603764686809641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (930287748055569542450968107888057415180357990217651137840424134404649 : Int) * (97620066785362112829049 : Int) * (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 : Int) = (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801 : Int) * 45087167285541945321025343325195324815489232344916625501970603764686809641 * 3559188450850588292175481 := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogP3 * (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801) (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801 : Int) * 160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 = (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801 : Int) * 160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 := rfl
  have hBridge19 : (q11EdgeS003G004082E0LogP3 * (q11EdgeS003G004082E0LogY ^ 2)) = q11EdgeS003G004082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 3 q11EdgeS003G004082E0LogP3 q11EdgeS003G004082E0LogP4 q11EdgeS003G004082E0LogP3_exact hBridge19
theorem q11EdgeS003G004082E0LogP5_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082E0LogP5 := by
  have hBridge1 : q11EdgeS003G004082E0LogP5 = N3.frac (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249) (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401) := rfl
  have hBridge2 : q11EdgeS003G004082E0LogP4 = N3.frac (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801) (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321) := rfl
  have hBridge3 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt4 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge8 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge10 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge9.trans hBridge8
  have hInt11 : (160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90814752094788821753553424915815128736737238948467382552227750194086781434106789462727848801 : Int) * (97620066785362112829049 : Int) * (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 : Int) = (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249 : Int) * 160473725084269360397564284887722318651857997034634471778189878508042943591720873296698329214612321 * 3559188450850588292175481 := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogP4 * (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249) (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249 : Int) * 571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 = (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249 : Int) * 571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 := rfl
  have hBridge19 : (q11EdgeS003G004082E0LogP4 * (q11EdgeS003G004082E0LogY ^ 2)) = q11EdgeS003G004082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 4 q11EdgeS003G004082E0LogP4 q11EdgeS003G004082E0LogP5 q11EdgeS003G004082E0LogP4_exact hBridge19
theorem q11EdgeS003G004082E0LogP6_exact : (q11EdgeS003G004082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082E0LogP6 := by
  have hBridge1 : q11EdgeS003G004082E0LogP6 = N3.frac (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201) (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881) := rfl
  have hBridge2 : q11EdgeS003G004082E0LogP5 = N3.frac (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249) (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401) := rfl
  have hBridge3 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hInt4 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge8 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge10 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge9.trans hBridge8
  have hInt11 : (571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8865342164589388616853773730602756493758490970074623117275995358295735648303348087429546207143729178855088032620249 : Int) * (97620066785362112829049 : Int) * (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 : Int) = (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201 : Int) * 571156228984903855974364531984900141027686671154551298448361870864497100289606741584326203217551555783781165070455116701401 * 3559188450850588292175481 := rfl
  have hBridge15 : (q11EdgeS003G004082E0LogP5 * (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201) (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201 : Int) * 2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 = (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201 : Int) * 2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 := rfl
  have hBridge19 : (q11EdgeS003G004082E0LogP5 * (q11EdgeS003G004082E0LogY ^ 2)) = q11EdgeS003G004082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0LogY ^ 2) 5 q11EdgeS003G004082E0LogP5 q11EdgeS003G004082E0LogP6 q11EdgeS003G004082E0LogP5_exact hBridge19
def q11EdgeS003G004082E0LogPositive : QI := ⟨((239849767767 : Rat) / 137438953472), ((1918798142457 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082E0LogPositive_exact : logPos q11EdgeS003G004082E0LogArgument q11EdgeS003G004082E0LogK = q11EdgeS003G004082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082E0LogArgument q11EdgeS003G004082E0LogK q11EdgeS003G004082E0LogDown q11EdgeS003G004082E0LogUp q11EdgeS003G004082E0LogY q11EdgeS003G004082E0LogH0 q11EdgeS003G004082E0LogP6 q11EdgeS003G004082E0LogPositive
    q11EdgeS003G004082E0LogDown_exact q11EdgeS003G004082E0LogUp_exact q11EdgeS003G004082E0LogY_exact q11EdgeS003G004082E0LogH0_exact q11EdgeS003G004082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0LogDown = N3.frac (787069526283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082E0LogUp = N3.frac (196767381571) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082E0LogY = N3.frac (-312442101493) (1886581154059) := rfl
  have hBridge7 : q11EdgeS003G004082E0LogH0 = N3.frac (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364) (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495) := rfl
  have hBridge8 : q11EdgeS003G004082E0LogP6 = N3.frac (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201) (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (787069526283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787069526282 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1886581154059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1886581154058 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-312442101493 : Int) * 1 < (0 : Int) * 1886581154059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312442101492 rfl
  have hBridge16 : q11EdgeS003G004082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082E0LogY) = N3.frac (312442101493) (1886581154059) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-312442101493) (1886581154059))
  have hInt18 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-312442101493 : Int) * (285350522022330407249188637138964178629467199287038330329635503807688444681898948569339754143966107501240353061001806948281364 : Int) * (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) = (-89155516762781488714131019106874595044239372320155287244233236226377980987025187388871638612248725893454687014472679786791318532808476452 : Int) * 1886581154059 * 282722333347527408707310443332525569808704902221502892731939126077926064643355337084241470592688020112971676709875282767193495 := rfl
  have hBridge22 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0) = N3.frac (-89155516762781488714131019106874595044239372320155287244233236226377980987025187388871638612248725893454687014472679786791318532808476452) (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-89155516762781488714131019106874595044239372320155287244233236226377980987025187388871638612248725893454687014472679786791318532808476452 : Int) * (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) = (-178311033525562977428262038213749190088478744640310574488466472452755961974050374777743277224497451786909374028945359573582637065616952904 : Int) * 1 * 533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) = N3.frac (-178311033525562977428262038213749190088478744640310574488466472452755961974050374777743277224497451786909374028945359573582637065616952904) (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3835141505702885872178807846390064392782568748199569893693121957847185625774660648820062470464132974748176529268094869715157770517435131558482777658857651057979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312442101493 : Int) * (865435294182302833011291017062213884352936607101456688218326396329818983753807973460774085196492002905325987128158071561629526961672813201 : Int) * (3835141505702885872178807846390064392782568748199569893693121957847185625774660648820062470464132974748176529268094869715157770517435131558482777658857651057979 : Int) = (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * 1886581154059 * 2032852653834443829922079069186260792945766573376768538346107433915755784748834111124530642856080214410785848769195594666570718023883884930970548881 := rfl
  have hBridge32 : ((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) = N3.frac (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093) (3835141505702885872178807846390064392782568748199569893693121957847185625774660648820062470464132974748176529268094869715157770517435131558482777658857651057979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1886581154059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-312442101493 : Int) * (-312442101493 : Int) * (3559188450850588292175481 : Int) = (97620066785362112829049 : Int) * 1886581154059 * 1886581154059 := rfl
  have hBridge37 : (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) = N3.frac (97620066785362112829049) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082E0LogY ^ 2) = (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogY) := pow_two q11EdgeS003G004082E0LogY
  have hBridge39 : (q11EdgeS003G004082E0LogY ^ 2) = N3.frac (97620066785362112829049) (3559188450850588292175481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3559188450850588292175481 - (97620066785362112829049 : Int) * 1) * (3559188450850588292175481 : Int) = (3461568384065226179346432 : Int) * 1 * 3559188450850588292175481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2)) = N3.frac (3461568384065226179346432) (3559188450850588292175481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3835141505702885872178807846390064392782568748199569893693121957847185625774660648820062470464132974748176529268094869715157770517435131558482777658857651057979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3559188450850588292175481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3729952703511600505556006068215299123210469256968586050601832795789941223336425556191676493408942664042004431305269150538812805311426646781971037235132328050688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3461568384065226179346432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * 3559188450850588292175481 * (3729952703511600505556006068215299123210469256968586050601832795789941223336425556191676493408942664042004431305269150538812805311426646781971037235132328050688 : Int) = (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * 3835141505702885872178807846390064392782568748199569893693121957847185625774660648820062470464132974748176529268094869715157770517435131558482777658857651057979 * (3461568384065226179346432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))) = N3.frac (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093) (3729952703511600505556006068215299123210469256968586050601832795789941223336425556191676493408942664042004431305269150538812805311426646781971037235132328050688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3729952703511600505556006068215299123210469256968586050601832795789941223336425556191676493408942664042004431305269150538812805311426646781971037235132328050688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * (1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 : Int) = (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * 1 * 3729952703511600505556006068215299123210469256968586050601832795789941223336425556191676493408942664042004431305269150538812805311426646781971037235132328050688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2)))) = N3.frac (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093) (1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G004082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G004082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((196767381571 : Int) * 1099511627776 - (787069526283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G004082E0LogUp - q11EdgeS003G004082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (787069526283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (787069526283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (787069526283 : Int) = (1 : Int) * 1099511627776 * (787069526283 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082E0LogUp - q11EdgeS003G004082E0LogDown) / q11EdgeS003G004082E0LogDown) = N3.frac (1) (787069526283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11397077705174334878087796319546747320920878285181790710172266876024820404639078088363455952082880362350569095654989071090816905118248087389355947107348780154880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-178311033525562977428262038213749190088478744640310574488466472452755961974050374777743277224497451786909374028945359573582637065616952904 : Int) * 1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 - (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * 533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205) * (11397077705174334878087796319546747320920878285181790710172266876024820404639078088363455952082880362350569095654989071090816905118248087389355947107348780154880 : Int) = (-3810097755862826195796849258087432776888759354061490621202414083173123737517314045221352141403106333055050398701712995550609997414341930629524968076791984761979 : Int) * 533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 * 1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) = N3.frac (-3810097755862826195796849258087432776888759354061490621202414083173123737517314045221352141403106333055050398701712995550609997414341930629524968076791984761979) (11397077705174334878087796319546747320920878285181790710172266876024820404639078088363455952082880362350569095654989071090816905118248087389355947107348780154880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11397077705174334878087796319546747320920878285181790710172266876024820404639078088363455952082880362350569095654989071090816905118248087389355947107348780154880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1086910028951104629334239608721422893611991718786410399453379333116991081680209931217523188789642368540818128171442896946984949600052651156364054404005888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3810097755862826195796849258087432776888759354061490621202414083173123737517314045221352141403106333055050398701712995550609997414341930629524968076791984761979 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11397077705174334878087796319546747320920878285181790710172266876024820404639078088363455952082880362350569095654989071090816905118248087389355947107348780154880) * (1086910028951104629334239608721422893611991718786410399453379333116991081680209931217523188789642368540818128171442896946984949600052651156364054404005888000000000000000000000 : Int) = (1896806628993013314990048972277767736858239908872257461493534155912738448975834632908617014933889889335677273923726297016082760305202903675522538278853990805294666497257745013 : Int) * 11397077705174334878087796319546747320920878285181790710172266876024820404639078088363455952082880362350569095654989071090816905118248087389355947107348780154880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogK : Rat) * L2.lo)) = N3.frac (1896806628993013314990048972277767736858239908872257461493534155912738448975834632908617014933889889335677273923726297016082760305202903675522538278853990805294666497257745013) (1086910028951104629334239608721422893611991718786410399453379333116991081680209931217523188789642368540818128171442896946984949600052651156364054404005888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-178311033525562977428262038213749190088478744640310574488466472452755961974050374777743277224497451786909374028945359573582637065616952904 : Int) * 1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 + (270398422020531374196175218767911425150273984028588395128453993264682245624325388969263827181306583219308712940546375793005809667424557023205672209093 : Int) * 533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205) * (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 : Int) = (-34290879773021609339913192161207620927528577420023277347677003284428174378540779388316376486008936007551729434191458536495388639498438312249023440138503919857581 : Int) * 533378625925031559433171501532259011380833062297213680215628599805029657400137548082405233693380675711673909403296763084890858821657646205 * 1864976351755800252778003034107649561605234628484293025300916397894970611668212778095838246704471332021002215652634575269406402655713323390985518617566164025344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) = N3.frac (-34290879773021609339913192161207620927528577420023277347677003284428174378540779388316376486008936007551729434191458536495388639498438312249023440138503919857581) (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (787069526283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34290879773021609339913192161207620927528577420023277347677003284428174378540779388316376486008936007551729434191458536495388639498438312249023440138503919857581 : Int) * 787069526283 + (1 : Int) * 102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920) * (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 : Int) = (-34290879772891285784088357129283945797408597823628214176616263678329689638885959869463047410529295375133180397029644010412337889089491606592511571724846973415341 : Int) * 102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 * 787069526283 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogUp - q11EdgeS003G004082E0LogDown) / q11EdgeS003G004082E0LogDown)) = N3.frac (-34290879772891285784088357129283945797408597823628214176616263678329689638885959869463047410529295375133180397029644010412337889089491606592511571724846973415341) (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9782190260559941664008156478492806042507925469077693595080413998052919735121889380957708699106781316867363153542986072522864546400473860407276489636052992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34290879772891285784088357129283945797408597823628214176616263678329689638885959869463047410529295375133180397029644010412337889089491606592511571724846973415341 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920) * (9782190260559941664008156478492806042507925469077693595080413998052919735121889380957708699106781316867363153542986072522864546400473860407276489636052992000000000000000000000 : Int) = (17071259663786140790796423959303339830040600416685125845598630254770311280874266394280675083889253992533905838809784033310018266249011046142052659630809573310920908937880207843 : Int) * 102573699346569013902790166875920725888287904566636116391550401884223383641751702795271103568745923261155121860894901639817352146064232786504203523966139021393920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogUp - q11EdgeS003G004082E0LogDown) / q11EdgeS003G004082E0LogDown)) + ((q11EdgeS003G004082E0LogK : Rat) * L2.hi)) = N3.frac (17071259663786140790796423959303339830040600416685125845598630254770311280874266394280675083889253992533905838809784033310018266249011046142052659630809573310920908937880207843) (9782190260559941664008156478492806042507925469077693595080413998052919735121889380957708699106781316867363153542986072522864546400473860407276489636052992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1086910028951104629334239608721422893611991718786410399453379333116991081680209931217523188789642368540818128171442896946984949600052651156364054404005888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1918798142136 : Int) * 1086910028951104629334239608721422893611991718786410399453379333116991081680209931217523188789642368540818128171442896946984949600052651156364054404005888000000000000000000000 ≤ (1896806628993013314990048972277767736858239908872257461493534155912738448975834632908617014933889889335677273923726297016082760305202903675522538278853990805294666497257745013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49850144462678964154472123592101904480062858943485534928081584693616018909068409867213975026585106452785747361579654970259895622859767099094179758379071730915459466776281088 rfl
  have hInt115 : (1896806628993013314990048972277767736858239908872257461493534155912738448975834632908617014933889889335677273923726297016082760305202903675522538278853990805294666497257745013 : Int) * 1099511627776 < ((1918798142136 : Int)+1) * 1086910028951104629334239608721422893611991718786410399453379333116991081680209931217523188789642368540818128171442896946984949600052651156364054404005888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037059884488425665179767485129320989131928859842924864525297748423375062771141521350309213763057262088032380809863241976725053977192884057269874645626816269084540533223718911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogK : Rat) * L2.lo))) = N3.frac (1918798142136) 1099511627776 := root129_rdn_cert (1918798142136 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9782190260559941664008156478492806042507925469077693595080413998052919735121889380957708699106781316867363153542986072522864546400473860407276489636052992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1918798142457 : Int)-1) * 9782190260559941664008156478492806042507925469077693595080413998052919735121889380957708699106781316867363153542986072522864546400473860407276489636052992000000000000000000000 < (17071259663786140790796423959303339830040600416685125845598630254770311280874266394280675083889253992533905838809784033310018266249011046142052659630809573310920908937880207843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2679436695115664368443406557935782593475650756531397167063756893135292638636087967194793047159799751796325795361395950415232666187392776922700614593625991882134592350131847167 rfl
  have hInt119 : (17071259663786140790796423959303339830040600416685125845598630254770311280874266394280675083889253992533905838809784033310018266249011046142052659630809573310920908937880207843 : Int) * 1099511627776 ≤ (1918798142457 : Int) * 9782190260559941664008156478492806042507925469077693595080413998052919735121889380957708699106781316867363153542986072522864546400473860407276489636052992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7102753565444277295564749920557023449032274712546296428016657104917627096485801413762915651946981565071037358181590122107631880213081083484575875042427000117865407649868152832 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogUp - q11EdgeS003G004082E0LogDown) / q11EdgeS003G004082E0LogDown)) + ((q11EdgeS003G004082E0LogK : Rat) * L2.hi))) = N3.frac (1918798142457) 1099511627776 := root129_rup_cert (1918798142457 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082E0LogPositive.lo = N3.frac (239849767767) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G004082E0LogPositive.hi = N3.frac (1918798142457) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1918798142136 : Int) * 137438953472 = (239849767767 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogK : Rat) * L2.lo))) = q11EdgeS003G004082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1918798142457 : Int) * 1099511627776 = (1918798142457 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082E0LogY * q11EdgeS003G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082E0LogY) * q11EdgeS003G004082E0LogP6) / ((1 : Rat) - (q11EdgeS003G004082E0LogY ^ 2))))) + ((q11EdgeS003G004082E0LogUp - q11EdgeS003G004082E0LogDown) / q11EdgeS003G004082E0LogDown)) + ((q11EdgeS003G004082E0LogK : Rat) * L2.hi))) = q11EdgeS003G004082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082E0LogValue : QI := ⟨((239849767767 : Rat) / 137438953472), ((1918798142457 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082E0LogValue_exact : logI q11EdgeS003G004082E0LogArgument = q11EdgeS003G004082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082E0LogArgument q11EdgeS003G004082E0LogK q11EdgeS003G004082E0LogPositive q11EdgeS003G004082E0LogValue q11EdgeS003G004082E0LogK_exact q11EdgeS003G004082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0LogArgument = N3.frac (9112876612851368774222475108658333942050481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (9112876612851368774222475108658333942050481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9112876612851368774222475108658333942050480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082E0LogPositive.lo = N3.frac (239849767767) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G004082E0LogPositive.hi = N3.frac (1918798142457) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082E0LogValue.lo = N3.frac (239849767767) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G004082E0LogValue.hi = N3.frac (1918798142457) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239849767767 : Int) * 137438953472 = (239849767767 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G004082E0LogPositive.lo = q11EdgeS003G004082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1918798142457 : Int) * 1099511627776 = (1918798142457 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082E0LogPositive.hi = q11EdgeS003G004082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082E0AtanMagnitude : Rat := ((3006277559711999408441 : Rat) / 274174847175000000000)
def q11EdgeS003G004082E0AtanReduced : Rat := ((274174847175000000000 : Rat) / 3006277559711999408441)
def q11EdgeS003G004082E0AtanRatio : Rat := ((274174847175000000000 : Rat) / 3006277559711999408441)
def q11EdgeS003G004082E0AtanDown : Rat := ((100276313987 : Rat) / 1099511627776)
def q11EdgeS003G004082E0AtanUp : Rat := ((25069078497 : Rat) / 274877906944)
def q11EdgeS003G004082E0AtanIndex : Nat := 0
theorem q11EdgeS003G004082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082E0AtanArgument = q11EdgeS003G004082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082E0AtanArgument = N3.frac (3006277559711999408441) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (3006277559711999408441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006277559711999408441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082E0AtanMagnitude = N3.frac (3006277559711999408441) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006277559711999408441 : Int) * 274174847175000000000 = (3006277559711999408441 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082E0AtanArgument = q11EdgeS003G004082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082E0AtanMagnitude = q11EdgeS003G004082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G004082E0AtanMagnitude = N3.frac (3006277559711999408441) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (3006277559711999408441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2732102712536999408440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (3006277559711999408441 : Int) = (274174847175000000000 : Int) * 1 * (3006277559711999408441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082E0AtanMagnitude) = N3.frac (274174847175000000000) (3006277559711999408441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082E0AtanReduced = N3.frac (274174847175000000000) (3006277559711999408441) := rfl
  have hInt14 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 3006277559711999408441 = (274174847175000000000 : Int) * 3006277559711999408441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082E0AtanMagnitude) = q11EdgeS003G004082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082E0AtanIndex_exact : atIdx q11EdgeS003G004082E0AtanReduced = q11EdgeS003G004082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G004082E0AtanReduced = N3.frac (274174847175000000000) (3006277559711999408441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3006277559711999408441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006277559711999408440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (274174847175000000000 : Int) * 8 < (1 : Int) * 3006277559711999408441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812878782311999408440 rfl
  have hBridge13 : q11EdgeS003G004082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082E0AtanIndex]
theorem q11EdgeS003G004082E0AtanRatio_exact : (q11EdgeS003G004082E0AtanReduced - (q11EdgeS003G004082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082E0AtanReduced * ((q11EdgeS003G004082E0AtanIndex : Rat) / 4)) = q11EdgeS003G004082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G004082E0AtanReduced = N3.frac (274174847175000000000) (3006277559711999408441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 1 - (0 : Int) * 3006277559711999408441) * (3006277559711999408441 : Int) = (274174847175000000000 : Int) * 3006277559711999408441 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082E0AtanReduced - ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (274174847175000000000) (3006277559711999408441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3006277559711999408441 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082E0AtanReduced * ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082E0AtanReduced * ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274174847175000000000 : Int) * 1 * (3006277559711999408441 : Int) = (274174847175000000000 : Int) * 3006277559711999408441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082E0AtanReduced - ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082E0AtanReduced * ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (274174847175000000000) (3006277559711999408441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082E0AtanRatio = N3.frac (274174847175000000000) (3006277559711999408441) := rfl
  have hInt35 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3006277559711999408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (274174847175000000000 : Int) * 3006277559711999408441 = (274174847175000000000 : Int) * 3006277559711999408441 := rfl
  have hBridge38 : ((q11EdgeS003G004082E0AtanReduced - ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082E0AtanReduced * ((q11EdgeS003G004082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082E0AtanDown_exact : rdn q11EdgeS003G004082E0AtanRatio = q11EdgeS003G004082E0AtanDown := by
  have hBridge1 : q11EdgeS003G004082E0AtanRatio = N3.frac (274174847175000000000) (3006277559711999408441) := rfl
  have hInt2 : 0 < (3006277559711999408441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100276313987 : Int) * 3006277559711999408441 ≤ (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2867691160412025835733 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 < ((100276313987 : Int)+1) * 3006277559711999408441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138586399299973572707 rfl
  have hBridge5 : (rdn q11EdgeS003G004082E0AtanRatio) = N3.frac (100276313987) 1099511627776 := root129_rdn_cert (100276313987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100276313987 : Int) * 1099511627776 = (100276313987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082E0AtanRatio) = q11EdgeS003G004082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082E0AtanUp_exact : rup q11EdgeS003G004082E0AtanRatio = q11EdgeS003G004082E0AtanUp := by
  have hBridge1 : q11EdgeS003G004082E0AtanRatio = N3.frac (274174847175000000000) (3006277559711999408441) := rfl
  have hInt2 : 0 < (3006277559711999408441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100276313988 : Int)-1) * 3006277559711999408441 < (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2867691160412025835732 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 ≤ (100276313988 : Int) * 3006277559711999408441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138586399299973572708 rfl
  have hBridge5 : (rup q11EdgeS003G004082E0AtanRatio) = N3.frac (100276313988) 1099511627776 := root129_rup_cert (100276313988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082E0AtanUp = N3.frac (25069078497) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100276313988 : Int) * 274877906944 = (25069078497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082E0AtanRatio) = q11EdgeS003G004082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082E0AtanH0 : Rat := ((8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082E0AtanH1 : Rat := ((2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082E0AtanH2 : Rat := ((1217197287999043573572592939480962602026860947830855264567489959199716246013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082E0AtanH3 : Rat := ((143759007763809892405678657372339056363543122397679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082E0AtanH4 : Rat := ((13207685963439546215242415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082E0AtanP1 : Rat := ((10055339146819411836169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082E0AtanP2 : Rat := ((101109845357558937142523204500601852096596561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082E0AtanP3 : Rat := ((1016693786152719351690567968455856176996537621484351256404620814809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082E0AtanP4 : Rat := ((10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082E0AtanP5 : Rat := ((102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082E0AtanP6 : Rat := ((1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082E0AtanH6_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 6 0 = q11EdgeS003G004082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082E0AtanH5_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 5 1 = q11EdgeS003G004082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10055339146819411836169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH6)) = q11EdgeS003G004082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E0AtanDown ^ 2) 5 0 q11EdgeS003G004082E0AtanH6 q11EdgeS003G004082E0AtanH5 q11EdgeS003G004082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cb58c6e4b8bfb9ad : q11EdgeS003G004082E0AtanH4 = N3.frac (13207685963439546215242415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanH4_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 4 2 = q11EdgeS003G004082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH4 = N3.frac (13207685963439546215242415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb58c6e4b8bfb9ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10055339146819411836169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10055339146819411836169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH5) = N3.frac (-10055339146819411836169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10055339146819411836169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13207685963439546215242415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH5)) = N3.frac (13207685963439546215242415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13207685963439546215242415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13207685963439546215242415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH5)) = q11EdgeS003G004082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E0AtanDown ^ 2) 4 1 q11EdgeS003G004082E0AtanH5 q11EdgeS003G004082E0AtanH4 q11EdgeS003G004082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4862b84014081084 : q11EdgeS003G004082E0AtanH3 = N3.frac (143759007763809892405678657372339056363543122397679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanH3_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 3 3 = q11EdgeS003G004082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH3 = N3.frac (143759007763809892405678657372339056363543122397679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4862b84014081084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E0AtanH4 = N3.frac (13207685963439546215242415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb58c6e4b8bfb9ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10055339146819411836169 : Int) * (13207685963439546215242415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-132807761707070928069448723796137511770599908135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH4) = N3.frac (-132807761707070928069448723796137511770599908135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-132807761707070928069448723796137511770599908135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143759007763809892405678657372339056363543122397679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH4)) = N3.frac (143759007763809892405678657372339056363543122397679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143759007763809892405678657372339056363543122397679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143759007763809892405678657372339056363543122397679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH4)) = q11EdgeS003G004082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E0AtanDown ^ 2) 3 2 q11EdgeS003G004082E0AtanH4 q11EdgeS003G004082E0AtanH3 q11EdgeS003G004082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b50a2764b6755ae5 : q11EdgeS003G004082E0AtanH2 = N3.frac (1217197287999043573572592939480962602026860947830855264567489959199716246013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanH2_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 2 4 = q11EdgeS003G004082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH2 = N3.frac (1217197287999043573572592939480962602026860947830855264567489959199716246013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b50a2764b6755ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E0AtanH3 = N3.frac (143759007763809892405678657372339056363543122397679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4862b84014081084
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10055339146819411836169 : Int) * (143759007763809892405678657372339056363543122397679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1445545578475353365726445706775985888317078540789734682156627659213851751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH3) = N3.frac (-1445545578475353365726445706775985888317078540789734682156627659213851751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1445545578475353365726445706775985888317078540789734682156627659213851751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217197287999043573572592939480962602026860947830855264567489959199716246013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH3)) = N3.frac (1217197287999043573572592939480962602026860947830855264567489959199716246013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217197287999043573572592939480962602026860947830855264567489959199716246013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217197287999043573572592939480962602026860947830855264567489959199716246013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH3)) = q11EdgeS003G004082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E0AtanDown ^ 2) 2 3 q11EdgeS003G004082E0AtanH3 q11EdgeS003G004082E0AtanH2 q11EdgeS003G004082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9dc76eb7cb1c3702 : q11EdgeS003G004082E0AtanH1 = N3.frac (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanH1_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 1 5 = q11EdgeS003G004082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH1 = N3.frac (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9dc76eb7cb1c3702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E0AtanH2 = N3.frac (1217197287999043573572592939480962602026860947830855264567489959199716246013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b50a2764b6755ae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10055339146819411836169 : Int) * (1217197287999043573572592939480962602026860947830855264567489959199716246013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12239331539419204720643448259623089997677214491768712858786989375675776833717995707827292055444197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH2) = N3.frac (-12239331539419204720643448259623089997677214491768712858786989375675776833717995707827292055444197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12239331539419204720643448259623089997677214491768712858786989375675776833717995707827292055444197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH2)) = N3.frac (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH2)) = q11EdgeS003G004082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E0AtanDown ^ 2) 1 4 q11EdgeS003G004082E0AtanH2 q11EdgeS003G004082E0AtanH1 q11EdgeS003G004082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f50666c6a7545e8e : q11EdgeS003G004082E0AtanH0 = N3.frac (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanH0_exact : hsum (-q11EdgeS003G004082E0AtanDown ^ 2) 0 6 = q11EdgeS003G004082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge8 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (-10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082E0AtanH0 = N3.frac (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f50666c6a7545e8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082E0AtanH1 = N3.frac (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9dc76eb7cb1c3702
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10055339146819411836169 : Int) * (2454825694949231940445606622366209602368446508830165236430046067658988006442921839568693918356301083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24684104909041179643569440567152583940838696489264443292591970883273602738751721557729163100194576978301575162792033271027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH1) = N3.frac (-24684104909041179643569440567152583940838696489264443292591970883273602738751721557729163100194576978301575162792033271027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24684104909041179643569440567152583940838696489264443292591970883273602738751721557729163100194576978301575162792033271027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH1)) = N3.frac (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082E0AtanDown ^ 2)) * q11EdgeS003G004082E0AtanH1)) = q11EdgeS003G004082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082E0AtanDown ^ 2) 0 5 q11EdgeS003G004082E0AtanH1 q11EdgeS003G004082E0AtanH0 q11EdgeS003G004082E0AtanH1_exact hBridge33
theorem q11EdgeS003G004082E0AtanP0_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a043326ee110280c : q11EdgeS003G004082E0AtanP1 = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanP1_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP1 = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a043326ee110280c
  have hBridge2 : q11EdgeS003G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge10 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10055339146819411836169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0AtanP0 * (q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10055339146819411836169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10055339146819411836169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E0AtanP0 * (q11EdgeS003G004082E0AtanDown ^ 2)) = q11EdgeS003G004082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0AtanDown ^ 2) 0 q11EdgeS003G004082E0AtanP0 q11EdgeS003G004082E0AtanP1 q11EdgeS003G004082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_282abf9b57b645b3 : q11EdgeS003G004082E0AtanP2 = N3.frac (101109845357558937142523204500601852096596561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanP2_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP2 = N3.frac (101109845357558937142523204500601852096596561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_282abf9b57b645b3
  have hBridge2 : q11EdgeS003G004082E0AtanP1 = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a043326ee110280c
  have hBridge3 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge10 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10055339146819411836169 : Int) * (10055339146819411836169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (101109845357558937142523204500601852096596561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0AtanP1 * (q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (101109845357558937142523204500601852096596561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101109845357558937142523204500601852096596561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (101109845357558937142523204500601852096596561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E0AtanP1 * (q11EdgeS003G004082E0AtanDown ^ 2)) = q11EdgeS003G004082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0AtanDown ^ 2) 1 q11EdgeS003G004082E0AtanP1 q11EdgeS003G004082E0AtanP2 q11EdgeS003G004082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c52fae6e633636ca : q11EdgeS003G004082E0AtanP3 = N3.frac (1016693786152719351690567968455856176996537621484351256404620814809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanP3_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP3 = N3.frac (1016693786152719351690567968455856176996537621484351256404620814809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c52fae6e633636ca
  have hBridge2 : q11EdgeS003G004082E0AtanP2 = N3.frac (101109845357558937142523204500601852096596561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_282abf9b57b645b3
  have hBridge3 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge10 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101109845357558937142523204500601852096596561 : Int) * (10055339146819411836169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1016693786152719351690567968455856176996537621484351256404620814809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0AtanP2 * (q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (1016693786152719351690567968455856176996537621484351256404620814809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1016693786152719351690567968455856176996537621484351256404620814809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1016693786152719351690567968455856176996537621484351256404620814809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E0AtanP2 * (q11EdgeS003G004082E0AtanDown ^ 2)) = q11EdgeS003G004082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0AtanDown ^ 2) 2 q11EdgeS003G004082E0AtanP2 q11EdgeS003G004082E0AtanP3 q11EdgeS003G004082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ca23ce4e43b4035 : q11EdgeS003G004082E0AtanP4 = N3.frac (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanP4_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP4 = N3.frac (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ca23ce4e43b4035
  have hBridge2 : q11EdgeS003G004082E0AtanP3 = N3.frac (1016693786152719351690567968455856176996537621484351256404620814809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c52fae6e633636ca
  have hBridge3 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge10 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1016693786152719351690567968455856176996537621484351256404620814809 : Int) * (10055339146819411836169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0AtanP3 * (q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E0AtanP3 * (q11EdgeS003G004082E0AtanDown ^ 2)) = q11EdgeS003G004082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0AtanDown ^ 2) 3 q11EdgeS003G004082E0AtanP3 q11EdgeS003G004082E0AtanP4 q11EdgeS003G004082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4e0a036cebf26d1 : q11EdgeS003G004082E0AtanP5 = N3.frac (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanP5_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP5 = N3.frac (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4e0a036cebf26d1
  have hBridge2 : q11EdgeS003G004082E0AtanP4 = N3.frac (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ca23ce4e43b4035
  have hBridge3 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge10 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10223200828229482553538921762409171362850098633387041366915647060745626676192839597026721 : Int) * (10055339146819411836169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0AtanP4 * (q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E0AtanP4 * (q11EdgeS003G004082E0AtanDown ^ 2)) = q11EdgeS003G004082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0AtanDown ^ 2) 4 q11EdgeS003G004082E0AtanP4 q11EdgeS003G004082E0AtanP5 q11EdgeS003G004082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc91c55c2ebc4307 : q11EdgeS003G004082E0AtanP6 = N3.frac (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanP6_exact : (q11EdgeS003G004082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G004082E0AtanP6 = N3.frac (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc91c55c2ebc4307
  have hBridge2 : q11EdgeS003G004082E0AtanP5 = N3.frac (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e4e0a036cebf26d1
  have hBridge3 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100276313987 : Int) * (100276313987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10055339146819411836169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082E0AtanDown ^ 2) = (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanDown) := pow_two q11EdgeS003G004082E0AtanDown
  have hBridge10 : (q11EdgeS003G004082E0AtanDown ^ 2) = N3.frac (10055339146819411836169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102797751493892549554107922700680330804632899585776591100154688303950049871606048081857415971850021487567271849 : Int) * (10055339146819411836169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082E0AtanP5 * (q11EdgeS003G004082E0AtanDown ^ 2)) = N3.frac (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082E0AtanP5 * (q11EdgeS003G004082E0AtanDown ^ 2)) = q11EdgeS003G004082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082E0AtanDown ^ 2) 5 q11EdgeS003G004082E0AtanP5 q11EdgeS003G004082E0AtanP6 q11EdgeS003G004082E0AtanP5_exact hBridge19
def q11EdgeS003G004082E0AtanSeries : QI := ⟨((14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Rat) / (45045 * 2 ^ 520)), ((14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082E0AtanShifted : QI := ⟨((14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Rat) / (45045 * 2 ^ 520)), ((14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082E0AtanPositive : QI := ⟨((4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G004082E0AtanValue : QI := ⟨((813554575861 : Rat) / 549755813888), ((406777287931 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9230a07c0c5aef43 : q11EdgeS003G004082E0AtanSeries.lo = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_052effb4cb704664 : q11EdgeS003G004082E0AtanSeries.hi = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanSeries_exact : atser q11EdgeS003G004082E0AtanRatio = q11EdgeS003G004082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082E0AtanRatio q11EdgeS003G004082E0AtanDown q11EdgeS003G004082E0AtanUp q11EdgeS003G004082E0AtanH0 q11EdgeS003G004082E0AtanP6 q11EdgeS003G004082E0AtanSeries
    q11EdgeS003G004082E0AtanDown_exact q11EdgeS003G004082E0AtanUp_exact q11EdgeS003G004082E0AtanH0_exact q11EdgeS003G004082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0AtanDown = N3.frac (100276313987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082E0AtanUp = N3.frac (25069078497) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082E0AtanH0 = N3.frac (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f50666c6a7545e8e
  have hBridge7 : q11EdgeS003G004082E0AtanP6 = N3.frac (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc91c55c2ebc4307
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100276313987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100276313987 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (100276313987 : Int) * (8922811722662097083514190490423283560611591875663995028665642699530070407549603017833991986015483008947102915722778031276813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (894746669948548810650345926987814698859423332675981029605283052977231637535661047493524141031330287248643222251020488912219406900683431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanH0) = N3.frac (894746669948548810650345926987814698859423332675981029605283052977231637535661047493524141031330287248643222251020488912219406900683431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100276313987 : Int) * (1033666254801551427754821297060213366329009660614473118761388439987332539825686147908810921767909640742419594654683103984699073706481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) = N3.frac (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) / (13 : Rat)) = N3.frac (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((894746669948548810650345926987814698859423332675981029605283052977231637535661047493524141031330287248643222251020488912219406900683431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanH0) - ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) / (13 : Rat))) = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((894746669948548810650345926987814698859423332675981029605283052977231637535661047493524141031330287248643222251020488912219406900683431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (103652241924246717344270606837084555567222026274533213813488127740241864066142686415420447435013800275731235063694269775153455158699144632849747 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14061870567095482214299042787319135062329803879084748978482760353843882861101000530434558148944803927417917059166778166733537411737002322507151068076822039781483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanH0) + ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) / (13 : Rat))) = N3.frac (14061870567095482214299042787319135062329803879084748978482760353843882861101000530434558148944803927417917059166778166733537411737002322507151068076822039781483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25069078497 : Int) * 1099511627776 - (100276313987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082E0AtanUp - q11EdgeS003G004082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14061870567095482214299042787319135062329803879084748978482760353843882861101000530434558148944803927417917059166778166733537411737002322507151068076822039781483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanH0) + ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G004082E0AtanUp - q11EdgeS003G004082E0AtanDown)) = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082E0AtanSeries.lo = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9230a07c0c5aef43
  have hBridge52 : q11EdgeS003G004082E0AtanSeries.hi = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_052effb4cb704664
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanH0) - ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) / (13 : Rat))) = q11EdgeS003G004082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanH0) + ((q11EdgeS003G004082E0AtanDown * q11EdgeS003G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G004082E0AtanUp - q11EdgeS003G004082E0AtanDown)) = q11EdgeS003G004082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0e24cc1ee666c245 : q11EdgeS003G004082E0AtanShifted.lo = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9dc0b684d3b3d8f4 : q11EdgeS003G004082E0AtanShifted.hi = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanShifted_exact : atanS q11EdgeS003G004082E0AtanReduced = q11EdgeS003G004082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082E0AtanReduced q11EdgeS003G004082E0AtanRatio q11EdgeS003G004082E0AtanIndex q11EdgeS003G004082E0AtanSeries q11EdgeS003G004082E0AtanShifted
    q11EdgeS003G004082E0AtanIndex_exact q11EdgeS003G004082E0AtanRatio_exact q11EdgeS003G004082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0AtanSeries.lo = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9230a07c0c5aef43
  have hBridge5 : q11EdgeS003G004082E0AtanSeries.hi = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_052effb4cb704664
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082E0AtanSeries.lo) = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082E0AtanSeries.hi) = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082E0AtanShifted.lo = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e24cc1ee666c245
  have hBridge17 : q11EdgeS003G004082E0AtanShifted.hi = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dc0b684d3b3d8f4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082E0AtanSeries.lo) = q11EdgeS003G004082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082E0AtanSeries.hi) = q11EdgeS003G004082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e63527191e0e82fd : q11EdgeS003G004082E0AtanPositive.lo = N3.frac (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63c5e4a52aa4ef80 : q11EdgeS003G004082E0AtanPositive.hi = N3.frac (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082E0AtanPositive_exact : atanP q11EdgeS003G004082E0AtanMagnitude = q11EdgeS003G004082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082E0AtanMagnitude q11EdgeS003G004082E0AtanReduced q11EdgeS003G004082E0AtanShifted q11EdgeS003G004082E0AtanPositive
    q11EdgeS003G004082E0AtanReduced_exact q11EdgeS003G004082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0AtanMagnitude = N3.frac (3006277559711999408441) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (3006277559711999408441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2732102712536999408440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082E0AtanShifted.lo = N3.frac (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e24cc1ee666c245
  have hBridge24 : q11EdgeS003G004082E0AtanShifted.hi = N3.frac (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dc0b684d3b3d8f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14061870567236101377748026657381719109545837055327194581819103979334333586347325400409694491303123115830412055007672570845901173065327776571624608888443880759403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082E0AtanShifted.hi) = N3.frac (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14061870567094763904262507757567939267024422883114668129840677838672155388375760654316579780127945063717192413530867349274546010447460509062901283004516391034773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082E0AtanShifted.lo) = N3.frac (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082E0AtanPositive.lo = N3.frac (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e63527191e0e82fd
  have hBridge46 : q11EdgeS003G004082E0AtanPositive.hi = N3.frac (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c5e4a52aa4ef80
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082E0AtanShifted.hi) = q11EdgeS003G004082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082E0AtanShifted.lo) = q11EdgeS003G004082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082E0AtanValue_exact : atanI q11EdgeS003G004082E0AtanArgument = q11EdgeS003G004082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082E0AtanArgument q11EdgeS003G004082E0AtanMagnitude q11EdgeS003G004082E0AtanPositive q11EdgeS003G004082E0AtanValue
    q11EdgeS003G004082E0AtanMagnitude_exact q11EdgeS003G004082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0AtanArgument = N3.frac (3006277559711999408441) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (3006277559711999408441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006277559711999408441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082E0AtanPositive.lo = N3.frac (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e63527191e0e82fd
  have hBridge10 : q11EdgeS003G004082E0AtanPositive.hi = N3.frac (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c5e4a52aa4ef80
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1627109151722 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1099458575986143944975567353944071206046513065077299759734687657684590752096788850256865827685136060597297221147430625428217342776715856684461304616749512640112748749737951232 rfl
  have hInt13 : (4364065699680058267797190263022311428340654990533593056522718208892752236639336620339346340386399224832430350112296590660039976601289990237510067733269454115726193083392093057 : Int) * 1099511627776 < ((1627109151722 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1849539022667490265719315243927912870185459754202897309110809535833216185084182456237472198491270994579936592583088242543986483645472293917282365888519325759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G004082E0AtanPositive.lo) = N3.frac (1627109151722) 1099511627776 := root129_rdn_cert (1627109151722 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1627109151724 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1114522645495824802119227484202831436950187210614546603821660565533296100366512477174771514443851997487694740530472970958825171925062416881599921780664297145878453218101428223 rfl
  have hInt17 : (4364065699682754066180113025441349020828940312264189214467553498340528385976857196099055635524101148093746103839461684513870999693263111988044673250800764774676493161992655999 : Int) * 1099511627776 ≤ (1627109151724 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1834474953157809408575655113669152639281785608665650465023836627984510836814458829319566511732555057689539073200045897013378654497125733720143748724604541254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G004082E0AtanPositive.hi) = N3.frac (1627109151724) 1099511627776 := root129_rup_cert (1627109151724 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082E0AtanValue.lo = N3.frac (813554575861) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G004082E0AtanValue.hi = N3.frac (406777287931) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627109151722 : Int) * 549755813888 = (813554575861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082E0AtanPositive.lo) = q11EdgeS003G004082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627109151724 : Int) * 274877906944 = (406777287931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082E0AtanPositive.hi) = q11EdgeS003G004082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082E0 : EV := ⟨⟨((19735082419 : Rat) / 1099511627776), ((19735082803 : Rat) / 1099511627776)⟩, ⟨((239849767767 : Rat) / 274877906944), ((1918798142457 : Rat) / 2199023255552)⟩, ⟨((813554575861 : Rat) / 549755813888), ((406777287931 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G004082E0AtU_exact : edge q11EdgeS003G004082E0U q11EdgeS003G004082Y = q11EdgeS003G004082E0 := by
  refine q11Edge082_exact q11EdgeS003G004082E0U q11EdgeS003G004082Y q11EdgeS003G004082E0LogArgument q11EdgeS003G004082E0AtanArgument q11EdgeS003G004082E0LogValue q11EdgeS003G004082E0AtanValue q11EdgeS003G004082E0
    q11EdgeS003G004082E0LogArgument_exact q11EdgeS003G004082E0AtanArgument_exact q11EdgeS003G004082E0LogValue_exact q11EdgeS003G004082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082E0U = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (3006277559711999408441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006277559711999408441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082E0LogValue.lo = N3.frac (239849767767) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G004082E0LogValue.hi = N3.frac (1918798142457) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (239849767767 : Int) * (274877906944 : Int) = (239849767767 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) = N3.frac (239849767767) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1918798142457 : Int) * (2199023255552 : Int) = (1918798142457 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) = N3.frac (1918798142457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082E0AtanValue.lo = N3.frac (813554575861) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G004082E0AtanValue.hi = N3.frac (406777287931) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((239849767767 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-35028139177 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) - (1 : Rat)) = N3.frac (-35028139177) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3006277559711999408441 : Int) * (-35028139177 : Int) * (346749585951648622945218068480000 : Int) = (-105304308766283843315813016593057 : Int) * 1261467645059924045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) - (1 : Rat))) = N3.frac (-105304308766283843315813016593057) (346749585951648622945218068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (813554575861 : Int) * (2167184912197803893407612928 : Int) = (697050629703786309508359375 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.lo) = N3.frac (697050629703786309508359375) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-105304308766283843315813016593057 : Int) * 2167184912197803893407612928 + (697050629703786309508359375 : Int) * 346749585951648622945218068480000) * (346749585951648622945218068480000 : Int) = (6223791986321966205524483406943 : Int) * 346749585951648622945218068480000 * 2167184912197803893407612928 := rfl
  have hBridge57 : ((q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.lo)) = N3.frac (6223791986321966205524483406943) (346749585951648622945218068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1918798142457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-280225113095 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) - (1 : Rat)) = N3.frac (-280225113095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (554799337522637796712348909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3006277559711999408441 : Int) * (-280225113095 : Int) * (554799337522637796712348909568000 : Int) = (-168486893833051129971790464526979 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) - (1 : Rat))) = N3.frac (-168486893833051129971790464526979) (554799337522637796712348909568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (406777287931 : Int) * (1083592456098901946703806464 : Int) = (348525314852321552952890625 : Int) * 252293529011984809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.hi) = N3.frac (348525314852321552952890625) (1083592456098901946703806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (554799337522637796712348909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (554799337522637796712348909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-168486893833051129971790464526979 : Int) * 1083592456098901946703806464 + (348525314852321552952890625 : Int) * 554799337522637796712348909568000) * (554799337522637796712348909568000 : Int) = (9958067371337505140089535473021 : Int) * 554799337522637796712348909568000 * 1083592456098901946703806464 := rfl
  have hBridge77 : ((q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.hi)) = N3.frac (9958067371337505140089535473021) (554799337522637796712348909568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346749585951648622945218068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (19735082419 : Int) * 346749585951648622945218068480000 ≤ (6223791986321966205524483406943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310179267109353811208614096928768 rfl
  have hInt80 : (6223791986321966205524483406943 : Int) * 1099511627776 < ((19735082419 : Int)+1) * 346749585951648622945218068480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36570318842294811736603971551231 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.lo))) = N3.frac (19735082419) 1099511627776 := root129_rdn_cert (19735082419 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (554799337522637796712348909568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((19735082803 : Int)-1) * 554799337522637796712348909568000 < (9958067371337505140089535473021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458371255285562956086123792695295 rfl
  have hInt84 : (9958067371337505140089535473021 : Int) * 1099511627776 ≤ (19735082803 : Int) * 554799337522637796712348909568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96428082237074840626225116872704 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.hi))) = N3.frac (19735082803) 1099511627776 := root129_rup_cert (19735082803 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082E0.g.lo = N3.frac (19735082419) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19735082419 : Int) * 1099511627776 = (19735082419 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.lo))) = q11EdgeS003G004082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082E0.g.hi = N3.frac (19735082803) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19735082803 : Int) * 1099511627776 = (19735082803 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082E0AtanValue.hi))) = q11EdgeS003G004082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082E0.l.lo = N3.frac (239849767767) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (239849767767 : Int) * 274877906944 = (239849767767 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.lo) = q11EdgeS003G004082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082E0.l.hi = N3.frac (1918798142457) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1918798142457 : Int) * 2199023255552 = (1918798142457 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082E0LogValue.hi) = q11EdgeS003G004082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082E0.a.lo = N3.frac (813554575861) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (813554575861 : Int) * 549755813888 = (813554575861 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G004082E0AtanValue.lo = q11EdgeS003G004082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082E0.a.hi = N3.frac (406777287931) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406777287931 : Int) * 274877906944 = (406777287931 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G004082E0AtanValue.hi = q11EdgeS003G004082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082E0_exact : edge (q11EdgeS003G004082X) q11EdgeS003G004082Y = q11EdgeS003G004082E0 := by
  rw [q11EdgeS003G004082E0U_exact]
  exact q11EdgeS003G004082E0AtU_exact

end Li2Lean.P0.Q11Data
end
